"""Runs the searches in searches.json and checks that the answers are still the same.

    python3 tests/searches.py [--data FILE] [--repeat N] [NAME...]

The answers are for game data v1.21.25.4. After a site update some of them will change, which is not a bug.
"""
import argparse
import json
import re
import statistics
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
STAT = re.compile(r"(\w+) (-?[\d.]+)")


def facts(text):
    """What has to agree: the outcome, the goal and EP of the build, and every ceiling. Items can differ, as many builds tie."""
    goal = re.search(r"Goal: most (.*?), player", text)
    names = set(re.findall(r"[A-Z][A-Za-z]+", goal[1])) | {"EP"} if goal else set()
    status = re.search(r"^(BEST BUILD.*|No build.*|Ran out.*)", text, re.M)
    totals = next((l for l in text.splitlines() if re.match(r"  (?:[A-Z][A-Za-z]+ -?[\d.]+(?:, |$))+$", l)), "")
    ceilings = re.findall(r"^\s+((?:all rules|no .+|shields allowed|class / .+|drawback allowed|at .+|\w+ >=.*): .*)", text, re.M)
    return {"outcome": status[1] if status else "none", "build": {k: float(v) for k, v in STAT.findall(totals) if k in names}, "ceilings": ceilings}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", help="only these searches")
    ap.add_argument("--solver", default=str(HERE.parent / "ao_solver"))
    ap.add_argument("--data", help="equipment .bin (left out: the solver downloads it)")
    ap.add_argument("--repeat", type=int, default=1, help="run each this many times and show the median time")
    ap.add_argument("--save", action="store_true", help="store the answers as the expected ones")
    a = ap.parse_args()
    file = HERE / "searches.json"
    tests, wrong, total = json.loads(file.read_text()), 0, 0.0
    for t in tests:
        if a.names and t["name"] not in a.names:
            continue
        times = []
        for _ in range(a.repeat):
            began = time.perf_counter()
            run = subprocess.run([a.solver, *(["--data", a.data] if a.data else []), *t["args"].split()], capture_output=True, text=True)
            times.append(time.perf_counter() - began)
        got, took = facts(run.stdout), statistics.median(times)
        total += took
        if a.save:
            t["expect"] = got
        ok = run.returncode == 0 and got == t.get("expect")
        wrong += not ok
        print(f"{t['name']:12} {took:7.3f} s  {'ok' if ok else 'DIFFERENT'}", flush=True)
        if not ok:
            print(f"    expected {t.get('expect')}\n    got      {got}\n    {run.stderr.strip()}")
    print(f"{total:.2f} s in total, {wrong} different")
    if a.save:
        file.write_text("[\n" + ",\n".join("  " + json.dumps(t) for t in tests) + "\n]\n")
    sys.exit(bool(wrong) and not a.save)


main()
