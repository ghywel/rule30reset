#!/usr/bin/env bash
# Recompute the counts in isolation. For an independent replay of just
# the 602 short-word exclusions use python3 replay.py instead.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$src"/*.py "$src"/*.cpp "$work/"
cd "$work"
mkdir data
export LIFT="$work/lift"
c++ -std=c++17 -O3 lift.cpp -o "$LIFT"
c++ -std=c++17 -O3 recurrent.cpp -o recurrent
echo 'Short words and two-run family'
python3 clocks.py 2 14 | "$LIFT" 12 6000000 > data/census.txt
python3 clocks.py pairs | "$LIFT" 48 6000000 > data/pairs.txt
printf '%s\n' 00000000000000111 0000000001111111 | "$LIFT" 256 6000000 > data/deep.txt
echo 'Sparse family'
python3 shortlist.py | "$LIFT" 32 20000 | gzip -n > data/sparselift.txt.gz
python3 -c 'from report import topwords; print(*topwords(),sep="\n")' | "$LIFT" 80 500000 > data/tops.txt
echo 'Extended census and deeper checks'
python3 widen.py
python3 focus.py
echo 'Independent full graphs, integer-row audit and backward images'
./recurrent > data/recurrent.csv
./recurrent 111111110000 19 20 > data/recurrent20.csv
python3 physical.py > data/physical.csv
python3 sparse.py > data/sparse.jsonl
python3 report.py
python3 phases.py
python3 - "$src/data" <<'PY'
from pathlib import Path
import gzip, sys
expected, actual = Path(sys.argv[1]), Path('data')
def contents(f):
    return gzip.decompress(f.read_bytes()) if f.suffix=='.gz' else f.read_bytes()
assert sorted(p.name for p in expected.iterdir())==sorted(p.name for p in actual.iterdir())
for p in actual.iterdir():
    assert contents(p)==contents(expected/p.name),p
print('All raw counts and tables agree.')
PY
