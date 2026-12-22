"""Cross-check all first-date phase tables. Use --rebuild to recompute the three C++ receipts."""
import contextlib
import io
from itertools import product
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
checks = here / "checks"
if "--rebuild" in sys.argv:
    with tempfile.TemporaryDirectory() as tmp:
        for source, args, table in [
            ("depth.cpp", ["12"], "checks/depth.txt"),
            ("positions.cpp", ["1", "12", "detailed"], "checks/positions.txt"),
            ("advance/jump.cpp", [], "advance/jump.txt"),
        ]:
            exe = Path(tmp) / "test"
            subprocess.run(["clang++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                            str(here / source), "-o", str(exe)], check=True)
            assert subprocess.check_output([str(exe), *args]) == (here / table).read_bytes(), source
            print("Reproduced", table)

diagonal = {}
ticks = {}
for line in (checks / "depth.txt").read_text().splitlines():
    if line.startswith("#"):
        continue
    tick, word, count, *offsets = line.split()
    assert word not in diagonal
    diagonal[word] = int(count), list(map(int, offsets))
    ticks[word] = int(tick)
cone = {"0": (1, [0])}
for line in (checks / "positions.txt").read_text().splitlines():
    if "phase=" not in line:
        continue
    word, count, offsets = re.fullmatch(r"\s*state=\d+ phase=([01]+) leaves=(\d+) positions: (.*)", line).groups()
    assert word not in cone
    cone[word] = int(count), list(map(int, offsets.split()))
assert diagonal == cone
print("Cones and diagonal pairs agree on every leaf count and position for", len(cone), "phases including T=0.")
east = []
for t in range(1, 13):
    records = [v for w, v in cone.items() if ticks[w] == t]
    assert sum(n for n, _ in records) == 3 * 4**(t-1)
    east.append(max(max(offsets) for _, offsets in records))
assert east == [1, 1, 6, 9, 15, 22, 30, 29, 30, 33, 38, 47]
print("Counts agree at T=1..12. Largest offsets", east)

with contextlib.redirect_stdout(io.StringIO()):
    m = runpy.run_path(str(here.parent / "assembly" / "places.py"))
hits = 0
for w in product((0, 1), repeat=6):
    rows = m["life"](w)
    phase = next("".join(map(str,w[:p])) for p in (1, 2, 3, 6) if w[:p]*(6//p) == w)
    if rows is None:
        assert phase not in cone
        continue
    assert ticks[phase] == len(rows)-1
    assert cone[phase][1] == m["places"](rows, 0)
    hits += 1
assert hits == 62
print("All 64 six-bit rings agree with the assembly code, including the two exceptions.")
