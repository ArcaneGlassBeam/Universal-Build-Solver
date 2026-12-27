"""Random searches on the full item list: the C++ solver against the original Python one.

    pip install numpy scipy ortools
    python3 tests/against_python.py --data equipment.bin [--seed 1] [--count 20] [--seconds 60] [--parallel 4]

Each search is run by both. The outcome, the goal, the EP and the ceilings have to agree, and the Python solver's own
engine and rule checker have to accept the build that the C++ solver found.
"""
import argparse
import contextlib
import io
import random
import re
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
PYTHON = HERE.parent / "python" / "ao_bounty_solver.py"
LATE = " (or less, the time ran out)"


def make(r):
    """A random command line."""
    a, level = [], 175
    if r.random() < 0.45:                                       # the bounty with some rules changed
        a += ["--set"] + [f"{s}={v}" for s, v in r.sample([
            ("EP", r.randrange(900, 1240, 7)), ("Defense", r.randrange(500, 1500, 50)), ("Dexterity", r.randrange(50, 300, 10)),
            ("Size", r.randrange(50, 300, 10)), ("Haste", r.randrange(20, 120, 10)), ("Range", r.randrange(20, 120, 10))], r.randint(1, 3))]
    else:
        if r.random() < 0.4:
            level = r.choice([20, 60, 100, 125, 140, 160])
            a += ["--level", str(level)]
        s = r.sample(["Power", "Defense", "Dexterity", "Size", "Haste", "Range", "EP", "Resistance", "Regeneration", "Pierce"], 4)
        a += ["--goal", s[0]] if r.random() < 0.75 else ["--goal", f"{s[0]}={r.randint(1, 5)}", f"{s[1]}={r.choice([0.1, 0.25, 0.5, 2, 3])}"]
        lows = [f"{x}={max(1, int((900 if x in ('Defense', 'EP') else 90) * r.uniform(0.2, 1.1) * level / 175))}" for x in s[2:2 + r.randint(0, 2)]]
        a += ["--min"] + lows if lows else []
    if r.random() < 0.3: a += ["--shields"]
    if r.random() < 0.25: a += ["--class-gear"]
    if r.random() < 0.15: a += r.choice([["--magic", "fire"], ["--magic", "none"], ["--style", "boxing"], ["--magic", "wind", "--style", "boxing"], ["--magic", "ice", "light"]])
    if r.random() < 0.2: a += ["--drawback"] + r.choice([[], ["5"], ["10"]])
    if r.random() < 0.15 and level > 160: a += ["--force", r.choice(["Vatrachos Helmet", "Glass Arcsphere", "Theurgist Hat", "Vatrachos Boots"])]
    if r.random() < 0.2: a += ["--ban", r.choice(["vatrachos", "dragon", "theurgist", "glass"])]
    if r.random() < 0.15: a += ["--tier", "Grand"]
    if r.random() < 0.12: a += ["--max", r.choice(["Haste=60", "Size=250", "Defense=900", "EP=1000"])]
    if r.random() < 0.15: a += r.choice([["--warded"], ["--insanity", "1"], ["--insanity", "2"]])
    return a


def close(a, b):
    """The same text, with numbers up to 0.01 apart: both round what they print, one maybe up and the other down."""
    number = r"-?\d+\.?\d*"
    x, y = [float(v) for v in re.findall(number, a)], [float(v) for v in re.findall(number, b)]
    return re.sub(number, "#", a) == re.sub(number, "#", b) and all(abs(p - q) < 0.0101 for p, q in zip(x, y))


def looser(a, b):
    """The same ceiling, but higher in a, which ran out of time. The Python solver stops after a minute."""
    if LATE not in a: return False
    (x, p), (y, q) = a.replace(LATE, "").rsplit(" ", 1), b.replace(LATE, "").rsplit(" ", 1)
    try:
        return x == y and float(p) > float(q) - 0.0101
    except ValueError:
        return False


def facts(text):
    """The outcome, the goal's value with the EP, and the ceilings."""
    status = re.search(r"^(BEST BUILD.*|No build.*|Ran out.*)", text, re.M)
    goal = re.search(r"Goal: most (.*?), player", text)
    weights = {name: float(w or 1) for w, name in re.findall(r"(?:(-?[\d.]+) x )?([A-Z][A-Za-z]+)", goal[1])} if goal else {}
    line = next((l for l in text.splitlines() if re.match(r"  (?:[A-Z][A-Za-z]+ -?[\d.]+(?:e[+-]\d+)?(?:, |$))+$", l)), "")
    ceilings = re.findall(r"^  ((?:all rules|no .*|shields allowed|class / .*|drawback allowed): .*)", text, re.M)
    stats = {k: float(v) for k, v in re.findall(r"(\w+) (-?[\d.]+)", line)}
    worth = f"goal {sum(w * stats.get(k, 0) for k, w in weights.items()):.4f}, EP {stats.get('EP', 0)}" if line else "no build"
    return status[1] if status else text[-300:], worth, ceilings


def parse(text, eng):
    """The build in the C++ solver's output, as the Python solver holds it."""
    gems = {g["name"]: g for g in eng.gem_base["rare"] + eng.gem_base["mystic"]}
    tiers = {t: k for k, t in enumerate(eng.tiers)}

    def grade(s):                                               # "Grand Malachite": the gem and its tier
        for t, k in tiers.items():
            if s.startswith(t + " ") and s[len(t) + 1:] in gems:
                return gems[s[len(t) + 1:]], k
        return gems[s], len(tiers) - 1

    def jewel(s):
        if s.startswith("Empowered "):
            return grade(s[10:]) * 2
        for at in [m.start() for m in re.finditer("-", s)]:
            with contextlib.suppress(KeyError):
                return grade(s[:at]) + grade(s[at + 1:])
        return grade(s) + (None, 5)

    slots = {"accessory": [], "chest": [], "legs": [], "shield": []}
    for line in text[text.index("BEST BUILD"):].splitlines()[1:]:
        m = re.match(r"  (.+) \(L(\d+)\) \| (.+?) \| (.+?) \| (.+)$", line)
        if not m:
            break
        name, level, enchant, mods, jewels = m.groups()
        mods = [] if mods == "no modifier" else mods.split(" + ")
        item = next(i for i in eng.items if i["name"] == name)
        slots[eng.slot(item)].append(dict(
            item=item, level=int(level), enchant=next((e for e in eng.enchants if e["name"] == enchant), None),
            modifier=next((x for x in mods if x in eng.mods), None), faction=next((x for x in mods if x in eng.factions), None),
            jewels=[] if jewels == "no jewels" else [jewel(x) for x in jewels.split(", ")]))
    return slots["accessory"] + [None] * (3 - len(slots["accessory"])) + [(slots[k] or [None])[0] for k in ("chest", "legs", "shield")]


def rescore(text, args, data):
    """Lets the Python solver print this build as if it had found it. Returns what differs, or nothing."""
    if "BEST BUILD" not in text:
        return ""
    sys.path.insert(0, str(PYTHON.parent))
    import ao_bounty_solver as ao

    def fake(eng, ask, *_, **__):
        b = parse(text, eng)
        t = eng.total(b, ao.points_for(eng, ask, b)[0])
        goal = sum(float(w) * t.get(s, 0) for s, w in ask.goal.items())
        return ao.Answer(build=b, goal=goal, bound=goal, proven="(proven" in text)

    ao.best_build, ao.ceiling, sys.argv = fake, (lambda *_: 0.0), ["x", "--data", data, *args]
    out = io.StringIO()
    try:
        with contextlib.redirect_stdout(out):
            ao.main()
    except SystemExit as e:
        return f"Python refuses it: {e}"
    skip = r"  (nothing can|found |Note: not every tie|all rules|no [\w ]+ (rule|max)|shields allowed:|class / Arc|drawback allowed:)|DROP|$|\d+\.\d ms|  .*\(L\d+\) \|"
    keep = lambda t: sorted(l for l in t.splitlines() if not re.match(skip, l) and "best found" not in l)
    theirs, ours = keep(out.getvalue()), keep(text)
    if len(theirs) == len(ours) and all(map(close, theirs, ours)):
        return ""
    return " // ".join(set(theirs) ^ set(ours))


def one(job):
    seed, k, data, solver, stop = job
    if time.time() > stop:
        return None
    args = make(random.Random(seed * 100003 + k))
    run = lambda cmd: subprocess.run([*cmd, "--data", data, *args], capture_output=True, text=True)
    new, old = run([solver, "--threads", "2", "--time", "60"]), run([sys.executable, str(PYTHON), "--time", "60"])
    show = " ".join(args)
    if new.returncode or old.returncode:
        return "same" if new.stderr.strip() == old.stderr.strip() else f"DIFFERENT error {old.stderr.strip()[-200:]!r} / {new.stderr.strip()[-200:]!r}: {show}"
    (s0, v0, d0), (s1, v1, d1) = facts(old.stdout), facts(new.stdout)
    if odd := rescore(new.stdout, args, data):
        return f"NOT ACCEPTED {odd}: {show}"
    if "not proven" in s0 or "Ran out" in s0:
        return f"python unsure ({v0}), c++ {s1} {v1}: {show}"
    if s0 == s1 and "Note: not every tie" in old.stdout and not close(v0, v1) and close(v0.split(",")[0], v1.split(",")[0]) and float(v0.split()[-1]) < float(v1.split()[-1]):
        return f"python ran out of time on the ties ({v0}), c++ {s1} {v1}: {show}"
    if s0 == s1 and "Note: not every tie" in new.stdout and not close(v0, v1) and close(v0.split(",")[0], v1.split(",")[0]) and float(v0.split()[-1]) > float(v1.split()[-1]):
        return f"c++ ran out of time on the ties ({v1}), python {s0} {v0}: {show}"
    if s0 == s1 and close(v0, v1) and len(d0) == len(d1) and all(close(x, y) or looser(x, y) for x, y in zip(d0, d1)) and not all(map(close, d0, d1)):
        return f"python ran out of time on a ceiling {[x for x in d0 if x not in d1]} / {[x for x in d1 if x not in d0]}: {show}"
    if s0 != s1 or not close(v0, v1) or len(d0) != len(d1) or not all(map(close, d0, d1)):
        return f"DIFFERENT {s0} {v0} {[x for x in d0 if x not in d1]} / {s1} {v1} {[x for x in d1 if x not in d0]}: {show}"
    return "same"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--solver", default=str(HERE.parent / "ao_solver"))
    ap.add_argument("--data", required=True)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=20)
    ap.add_argument("--seconds", type=float, default=60, help="start no new searches after this long")
    ap.add_argument("--parallel", type=int, default=4)
    a = ap.parse_args()
    began, same, wrong = time.time(), 0, 0
    with ProcessPoolExecutor(a.parallel) as pool:
        for k, o in enumerate(pool.map(one, [(a.seed, k, a.data, a.solver, began + a.seconds) for k in range(a.count)])):
            same += o == "same"
            wrong += bool(o) and o.startswith(("DIFFERENT", "NOT"))
            if o and o != "same":
                print(f"#{k} {o}", flush=True)
    print(f"{same} the same, {wrong} wrong; {time.time() - began:.0f} s")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
