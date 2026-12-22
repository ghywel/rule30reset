#!/usr/bin/env bash
# From this checkout, pass a new output directory. Optional second argument is a built kit.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
if [[ $# -ge 2 ]]; then kit=$(cd "$2" && pwd); fi
cd "$out"
for name in scan moves prefix; do
  c++ -O3 -std=c++17 -Wall -Wextra -Werror "$src/$name.cpp" -o "$name"
done
./scan 8388608 > rows.bin
./moves 8388608 rows.bin > moves.csv
./prefix > prefix.csv
shasum -a 256 -c - <<'HASH'
8fcceadbc9b83f93f58fccc6f2b3fefbeb5a8959707ab96bbc79e6293b5529f5  rows.bin
cd8eadebe8399b9eba5b426a98030b162baa2155e19474ae76d34fcc7d0a4622  moves.csv
f2a9f4de0ae5752dc53761ac1bb20cc51d17b42f26f696388c5d93c1fe42f8df  prefix.csv
HASH
python3 -I "$src/totals.py" 8388608 rows.bin moves.csv one-cell-leads.csv > totals.txt
echo '362a12f4a657d0b204bfdc500944ea58f5fa85136782ca10a57dad57eee2c13f  one-cell-leads.csv' | shasum -a 256 -c -
python3 -I "$src/phases.py" rows.bin prefix.csv > phases.txt
python3 -I "$src/figures.py" rows.bin prefix.csv
cmp bands.svg "$src/bands.svg"
cmp phases.svg "$src/phases.svg"
python3 -I "$src/control.py" rows.bin
python3 -I "$src/potential.py" "$src/FiveRows.lean" > potential.txt
for name in check stripes cost dual five_rows; do
  python3 -I "$src/$name.py" > "$name.txt"
done
for name in totals phases potential check stripes cost dual five_rows; do
  diff -u "$src/$name.txt" "$name.txt"
done
if [[ $# -ge 2 ]]; then
  bash "$src/verify.sh" "$kit" "$out/lean" > verified.txt
  diff -u "$src/verified.txt" verified.txt
fi
