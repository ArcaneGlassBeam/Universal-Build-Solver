"""Lets the solver write certificates, has the checker in proof/ confirm them, and makes sure that altered ones are refused.

    make && make proof
    python3 tests/certificates.py [--data FILE] [NAME...]

The names are those in searches.json. Left out, it takes the searches that have a small certificate for game data v1.21.25.4.
"""
import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKER = HERE.parent / "proof/.lake/build/bin/check_proof"
SMALL = ["default", "shields", "defense", "power", "level100", "weighted", "max_size", "tier_grand"]


def altered(text):
    """Certificates that claim too much or prove too little. Each differs from the right one in one place."""
    def number(word, change):
        return re.sub(rf"(?<=\b{word} )-?\d+", lambda m: str(int(m[0]) + change), text, count=1)
    yield "a lower goal for the build", number("best", -1)
    yield "a higher goal for the build", number("best", 1)
    yield "a lower EP rule", number("lowEP", -1)
    yield "shields allowed", text.replace("shields 0", "shields 1", 1)
    yield "insanity allowed", number("insanity", 1)
    yield "a higher level", number("level", 5)
    yield "a lower price", number("prices", -100)
    yield "a best piece that is worth less", number("best-pieces", -1)
    yield "the same, with the slack corrected", re.sub(r"(?<=\bslack )\d+", lambda m: str(int(m[0]) - 1), number("best-pieces", -1), count=1)
    yield "the end missing", text[:len(text) // 2]
    parts = re.split(r"(?=\bcases\b)", text)
    for k in range(1, len(parts)):
        yield f"part {k} of the cases closed without a reason", "".join(parts[:k] + ["cases e\n"] + parts[k + 1:]) + ("end\n" if k + 1 == len(parts) else "")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", default=SMALL)
    ap.add_argument("--data", default=str(HERE.parent / "ao_gear_equipment.bin"))
    a = ap.parse_args()
    args = {t["name"]: t["args"].split() for t in json.loads((HERE / "searches.json").read_text())}
    wrong = 0
    with tempfile.TemporaryDirectory() as folder:
        file = Path(folder) / "certificate"

        def verdict():
            run = subprocess.run([CHECKER, a.data, file], capture_output=True, text=True)
            last = re.search(r"^(VERIFIED|REFUSED).*|uncaught exception.*", run.stdout + run.stderr, re.M)
            return run.returncode == 0 and "VERIFIED" in run.stdout, last[0] if last else "no verdict"

        for name in a.names:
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
