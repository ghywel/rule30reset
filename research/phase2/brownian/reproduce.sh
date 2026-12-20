#!/usr/bin/env bash
# Supply an unused output directory. Optionally reuse saved orbit and quad directories.
set -euo pipefail
if [[ $# != 1 && $# != 3 ]]; then
  echo 'usage: bash reproduce.sh NEW_OUTPUT [ORBIT_DIR QUAD_DIR]' >&2; exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
if [[ $# == 3 ]]; then
  orbit=$(cd "$2" && pwd)
  quad=$(cd "$3" && pwd)
else
  orbit=$out
  quad=$out
  cd "$out"
  c++ -std=c++17 -O3 -pthread "$here/../tensor/returning/tile.cpp" -o tile
  c++ -std=c++17 -O3 "$here/../tensor/neural/rows.cpp" -o rows
  c++ -std=c++17 -O3 "$here/../tensor/entrance/quad.cpp" -o quad
  ./tile 12583168 2 > extend.cols
  ./rows 1048576 > rows.bin
  ./quad 1048576 0 seed.quad
  ./quad 1048576 1 ctrl1.quad
  ./quad 1048576 2 ctrl2.quad
fi
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$out"
for name in cones walks film; do
   python3 -I "$here/$name.py" "$orbit" "$quad" > "$name.txt"
   diff -u "$here/$name.txt" "$name.txt"
   echo "$name matches"
done
