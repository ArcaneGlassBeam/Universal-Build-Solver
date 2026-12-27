#!/usr/bin/env python3
"""Prints what the compiler makes of `find`, the hottest function of the search, next to the C++ it comes from.

    python3 docs/assembly/listing.py > docs/assembly/find.s

Builds the solver with the flags of the Makefile plus -g, which adds line numbers and leaves the instructions
as they are. Needs objdump and addr2line (binutils). --binary FILE skips the build."""
import argparse
import pathlib
import re
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
SOURCE = (ROOT / "search.hpp").read_text().splitlines()
FIRST = next(k for k, line in enumerate(SOURCE, 1) if "auto find = [&](F16 want, int from) -> int {" in line)
LAST = next(k for k in range(FIRST, len(SOURCE)) if SOURCE[k - 1] == "        };")


def run(*command, **more):
    return subprocess.run([str(x) for x in command], check=True, capture_output=True, text=True, **more).stdout


def build(folder):
    line = next(x for x in run("make", "-n", "-B", "ao_solver", cwd=ROOT).splitlines() if "ao_solver.cpp" in x)
    out = pathlib.Path(folder) / "ao_solver"
    subprocess.run(line.replace("-o ao_solver", f"-g -o {out}"), shell=True, check=True, cwd=ROOT)
    return out, line


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--binary", help="a solver that was built with -g")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        binary, line = (args.binary, None) if args.binary else build(folder)
        symbols = [x.split(None, 3) for x in run("nm", "-C", "-S", "--defined-only", binary).splitlines()]
        start, size = next((int(x[0], 16), int(x[1], 16)) for x in symbols if len(x) == 4 and "::accessories(" in x[3]
                           and x[3].rstrip().endswith("{lambda(float __vector(16), int)#1}::operator()(float __vector(16), int) const"))
        dump = run("objdump", "-d", "-C", "--no-show-raw-insn", f"--start-address={start}", f"--stop-address={start + size}", binary)
        code = [(int(m[1], 16), m[2].strip()) for m in re.finditer(r"^ *([0-9a-f]+):\t(.*)$", dump, re.M)]
        where = run("addr2line", "-a", "-i", "-e", binary, *(hex(a) for a, _ in code))
    lines = {}                                                  # address: the line of `find` it was made for
    for part in re.split(r"^0x", where, flags=re.M)[1:]:
        at, *chain = part.splitlines()                          # from the innermost inlined function outwards
        own = [int(m[1]) for m in (re.search(r"search\.hpp:(\d+)", x) for x in chain) if m]
        own = [x for x in own if FIRST <= x <= LAST]
        lines[int(at, 16)] = own[-1] if own else None
    goals = sorted({int(m[1], 16) for _, text in code for m in [re.match(r"j\w+\s+([0-9a-f]+)", text)] if m})
    name = {a: f".L{k}" for k, a in enumerate(goals, 1)}
    print(f"# What g++ makes of `find`, the function that looks for the last accessory: search.hpp, lines {FIRST} to {LAST}.")
    print(f"# {len(code)} instructions, {size} bytes. Made by docs/assembly/listing.py. Compiler: {run('g++', '--version').splitlines()[0]}")
    if line: print(f"# {line}")
    print("# AT&T syntax: the last operand is the destination. zmm: 16 floats, 16 int or 512 bits. k0 to k7: one bit per number.")
    now = None
    for at, text in code:
        if at in name: print(f"{name[at]}:")
        if lines[at] and lines[at] != now:
            now = lines[at]
            print(f"\n# {now}: {SOURCE[now - 1].strip()}")
        text = re.sub(r"\s*<.*>$", "", text) if not text.startswith("call") else re.sub(r"[0-9a-f]+ <(.*)>$", r"\1", text)
        text = re.sub(r"^(j\w+\s+)([0-9a-f]+)$", lambda m: m[1] + name[int(m[2], 16)], text)
        text = re.sub(r"\s+#\s.*$", "", text)
        print("    " + re.sub(r"\s+", " ", text, count=1).strip())


if __name__ == "__main__":
    main()
