#!/usr/bin/env bash
# bash reproduce.sh NEW_OUTPUT_DIRECTORY
# Builds quad and fp, evolves the single seed and two random rows for 2^20
# ticks, runs the one-row test on every primitive trial through length 10
# and compares every table with the stored copy. About 75 seconds.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
cd "$out"
c++ -std=c++17 -O3 -Wall -Wextra "$here/quad.cpp" -o quad
c++ -std=c++17 -O3 -Wall -Wextra "$here/fp.cpp" -o fp
./quad 1048576 0 seed.quad
./quad 1048576 1 ctrl1.quad
./quad 1048576 2 ctrl2.quad
shasum -a 256 -c - <<'SUMS'
643332e300bb4c345bed3af980fff6aa2ac4d2dbe5b93da4047bcf9972d392e9  seed.quad
b6af3472a6131d05a18a988d593f995d7579f7c7f8b6566f9625aa143cf5873f  ctrl1.quad
72eb379e6d08049798ae857b293d65e93b11a2ad9f9bd2b71f188ed5eeb2b007  ctrl2.quad
SUMS
for name in seed ctrl1 ctrl2; do
  ./fp "$name.quad" 10 > "$name.fp"
  diff -u "$here/$name.fp" "$name.fp"
done
python3 -I "$here/summary.py" "$out" | diff -u "$here/summary.txt" -
echo 'All comparisons passed.'
