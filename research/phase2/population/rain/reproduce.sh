#!/usr/bin/env bash
# Provide a built kit and an unused scratch directory. See README.md.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
test ! -e "$out/counts.bin"
for name in countdown flips example roots chains extrema slopes; do
  python3 -I "$here/$name.py" > "$out/$name.txt"
  diff -u "$here/$name.txt" "$out/$name.txt"
  echo "$name OK"
done
c++ -std=c++17 -O3 "$here/../census.cpp" -o "$out/census"
"$out/census" 1048576 > "$out/counts.bin"
for name in shock streaks triangles; do
  python3 -I "$here/$name.py" "$out/counts.bin" > "$out/$name.txt"
  diff -u "$here/$name.txt" "$out/$name.txt"
  echo "$name OK"
done
bash "$here/verify.sh" "$kit" "$out/lean" > "$out/verified.txt"
diff -u "$here/verified.txt" "$out/verified.txt"
cat "$out/verified.txt"
