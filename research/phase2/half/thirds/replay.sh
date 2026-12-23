#!/usr/bin/env bash
# Run from anywhere, supplying an output directory in scratch.
set -euo pipefail
mkdir -p "$1"
out=$(cd "$1" && pwd)
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for name in wide local rays; do
  c++ -O3 -std=c++20 "$name.cpp" -o "$out/$name"
done
python3 ../doubling/seed.py > "$out/early"
"$out/wide" 34359738368 < "$out/early" > "$out/last.csv" 2> "$out/last.log"
for top in 68719476736 137438953472 274877906944; do
  read -r tag j a b m i < <(tail -1 "$out/last.log")
  test "$tag" = end
  if [ "$j" = 34359738368 ]; then
    "$out/rays" "$j" "$a" "$b" "$m" "$i" > "$out/rays.txt"
    cmp "$out/rays.txt" rays.txt
    python3 rays.py "$out/rays.txt" > "$out/comparison.txt"
  fi
  "$out/wide" "$top" "$j" "$a" "$b" "$m" "$i" >> "$out/last.csv" 2>> "$out/last.log"
done
cmp "$out/last.log" wide.log.txt
python3 local.py "$out/last.log" "$out/local" > "$out/local.txt"
python3 peaks.py "$out/early" "$out/last.log" "$out/local" > "$out/peaks.txt"
python3 model.py "$out/last.csv" "$out/last.log" "$top" > "$out/model.txt"
python3 rough.py "$out/last.csv" "$top" > "$out/rough.txt"
python3 error.py "$out/last.csv" "$top" > "$out/narrow.txt"
python3 error.py "$out/last.csv" "$top" --broad > "$out/broad.txt"
python3 sample.py "$out/last.csv" "$out/last.log" > "$out/curve.csv"
for record in peaks.txt comparison.txt local.txt model.txt rough.txt narrow.txt broad.txt curve.csv; do
  cmp "$out/$record" "$record"
done
(cd "$out" && shasum -a 256 early last.csv)
