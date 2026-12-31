"""Lets the solver write certificates, has the checker in proof/ confirm them, and makes sure that altered ones are refused.

    make && make proof
    python3 tests/certificates.py [--data FILE] [NAME...]

The names are those in searches.json and in MORE below. Left out, it takes all of them.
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
ALTER = "default", "everything"                             # between them they have every kind of step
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
    # the prices, a line per row, then the jewels, then the tree of cases in one line. What the letters mean is in proof/BuildProof/File.lean
    head, tree = text.rsplit("\npieces", 1)
    zero = " 0" * int(re.search(r"\brules (\d+)", text)[1])

    def last(step, new, text=tree):
        """The last step of that kind, with other numbers."""
        found = [*re.finditer(rf"(?<= {step} )[\d ]*\d", text)]
        return text if not found else text[:found[-1].start()] + new(found[-1][0].split()) + text[found[-1].end():]

    def row(k, change):
        lines = head.split("\n"); at = next(i for i, l in enumerate(lines) if l.startswith("prices ")) + 1 + k
        return "\n".join(lines[:at] + [change(lines[at])] + lines[at + 1:]) + "\npieces" + tree
    closing = int(re.findall(r" x (\d+)", tree)[-1])
    yield "no cases", head + "\npieces r\nend\n"
    yield "a case closed by prices of 0", row(closing, lambda _: zero)
    yield "a price below 0", row(closing, lambda l: re.sub(r"\d+$", "-1", l))
    yield "a last slot without the ways to fill it", head + "\npieces" + last("l", lambda n: "0")
    yield "a slot that is not there", head + "\npieces" + last("w", lambda n: f"{HUGE} {n[1]}")
    yield "branches without a reason", head + "\npieces" + re.sub(r"(?<= w )(\d+ \d+) x \d+", r"\1 r", tree)
    yield "sockets without the ways to fill them", head + "\npieces" + re.sub(r"(?<= f )(\d+ \d+) \d[\d ]*(?= )", r"\1 0", tree)
    yield "a known problem that claims more than it proves", re.sub(r"(?<=\njewels )(\d+\s+)-?\d+", lambda m: m[1] + str(HUGE), text)
    yield "another known problem", head + "\npieces" + re.sub(r"(?<= u )\d+", "0", tree)
    yield "a known problem that is not there", head + "\npieces" + last("u", lambda n: str(HUGE))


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

        for name in a.names or args:
            file.unlink(missing_ok=True)
            run = subprocess.run([HERE.parent / "ao_solver", "--data", a.data, "--certificate", file, *args[name]], capture_output=True, text=True)
            ok, said = verdict() if file.exists() else (False, (run.stdout + run.stderr).strip().splitlines()[-1])
            wrong += not ok
            print(f"{name:12} {'ok   ' if ok else 'WRONG'} {said}", flush=True)
            if name in ALTER and ok:
                right = file.read_text()
                for what, text in altered(right):
                    if text == right:
                        continue                            # there is nothing of that kind in it
                    file.write_text(text)
                    ok, said = verdict()
                    ok = not ok
                    wrong += not ok
                    print(f"  {'ok   ' if ok else 'WRONG'} {what}: {said}", flush=True)
    print(f"{wrong} wrong")
    sys.exit(bool(wrong))


main()
