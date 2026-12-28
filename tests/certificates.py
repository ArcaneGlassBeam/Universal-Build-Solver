"""Lets the solver write certificates, has the checker in proof/ confirm them, and makes sure that altered ones are refused.

    make && make proof
    python3 tests/certificates.py [--data FILE] [NAME...]

The names are those in searches.json and in MORE below. Left out, it takes all but "everything", whose certificate has 80 MB.
"""
import argparse
import json
import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKER = HERE.parent / "proof/.lake/build/bin/check_proof"
HUGE = 10**12
MORE = {
    "impossible": "--min Size=300 --max Size=250",
    "max_ep": "--min Defense=1000 Dexterity=200 Size=200 EP=1100 --max EP=1110",
    "forced": "--goal Power=1 Resistance=2 --min Size=199 EP=860 Haste=76 Dexterity=234 --max Range=7 --class-gear --force 'Earthmancer Hat'",
    "insanity7": "--goal EP --insanity 7",                  # more than the site counts
    "free_rule": "--goal Defense=2 Resistance=1/3 --min Resistance=19 Pierce=6 Regeneration=24 --style boxing --drawback",  # some cases have rules with a price of 0
}


def altered(text):
    """Certificates that claim too much or prove too little. Each differs from the right one in one place."""
    def number(word, change, text=text):
        return re.sub(rf"(?<=\b{word} )-?\d+", lambda m: str(int(m[0]) + change), text, count=1)

    def claim(new):
        return re.sub(r"(?<=\nclaim ).*?(?=\nalways)", new, text, count=1, flags=re.S)
    yield "a lower goal for the build", number("best", -1)
    yield "a higher goal for the build", number("best", 1)
    yield "no build at all", claim("impossible")
    yield "a lower ceiling", claim("at-most 1012/10")
    yield "a lower EP rule", number("lowEP", -1)
    yield "shields allowed", text.replace("shields 0", "shields 1", 1)
    yield "class gear allowed", text.replace("class-gear 0", "class-gear 1", 1)
    yield "drawback allowed", re.sub(r"\ndrawback \S+", "\ndrawback -", text, count=1)
    yield "insanity allowed", number("insanity", 1)
    yield "a higher level", number("level", 5)
    yield "a lower price", number("prices", -100)
    yield "a best piece that is worth less", number("best-pieces", -1)
    yield "the same, with the slack corrected", number("slack", -1, number("best-pieces", -1))
    yield "less slack", number("slack", -1)
    yield "the end missing", text[:len(text) // 2]
    # the cases: "case", the open slots, what the decided ones bring (a number per rule), free sockets, "pieces" or "gems", the steps
    head, *cases = re.split(r"(?=\ncase )", text.removesuffix("\nend\n"))

    def case(k, steps=None, base=None):
        words = cases[k].split()
        at = 2 + 2 * int(words[1]); kind = next(i for i, w in enumerate(words) if w in ("pieces", "gems"))
        if base is not None:
            words[at:kind - 1] = [str(int(x) + base) for x in words[at:kind - 1]]
        return head + "".join(cases[:k]) + "\n" + " ".join(words if steps is None else words[:kind + 1] + [steps]) + "".join(cases[k + 1:]) + "\nend\n"
    last = len(cases) - 1
    used = int(re.search(r" u (\d+)", text)[1])
    yield "a last case that uses itself", case(last, f"u {last}")
    yield "a last case without a reason", case(last, "d 0")
    yield "a last case closed by no prices", case(last, "l 0 r")
    yield "a last case closed by prices of 0", case(last, "x " + "0 " * int(re.search(r"\brules (\d+)", text)[1]))
    yield "a last case for less than all builds", case(last, base=-1)
    yield "a used case that claims more than it proves", case(used, base=HUGE)
    yield "one case fewer", head + "".join(cases[:last]) + "\nend\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*")
    ap.add_argument("--data", default=str(HERE.parent / "ao_gear_equipment.bin"))
    a = ap.parse_args()
    args = {t["name"]: t["args"].split() for t in json.loads((HERE / "searches.json").read_text())} | {k: shlex.split(v) for k, v in MORE.items()}
    wrong = 0
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder) / "certificate"

        def verdict():
            run = subprocess.run([CHECKER, a.data, file], capture_output=True, text=True)
            said = [m[0] for m in re.finditer(r"^(VERIFIED|REFUSED).*|uncaught exception.*", run.stdout + run.stderr, re.M)]
            ok = run.returncode == 0 and bool(said) and all(x.startswith("VERIFIED") for x in said)
            return ok, f"{len(said)} claims, the last one {said[-1]}" if len(said) > 1 else said[0] if said else "no verdict"

        for name in a.names or [n for n in args if n != "everything"]:
            file.unlink(missing_ok=True)
            run = subprocess.run([HERE.parent / "ao_solver", "--data", a.data, "--certificate", file, *args[name]], capture_output=True, text=True)
            ok, said = verdict() if file.exists() else (False, (run.stdout + run.stderr).strip().splitlines()[-1])
            wrong += not ok
            print(f"{name:12} {'ok   ' if ok else 'WRONG'} {said}", flush=True)
            if name == "default" and ok:
                right = file.read_text()
                for what, text in altered(right):
                    file.write_text(text)
                    ok, said = verdict()
                    ok = not ok and text != right
                    wrong += not ok
                    print(f"  {'ok   ' if ok else 'WRONG'} {what}: {said}", flush=True)
    print(f"{wrong} wrong")
    sys.exit(bool(wrong))


main()
