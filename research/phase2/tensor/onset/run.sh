#!/usr/bin/env bash
# bash run.sh NEW_OUTPUT_DIRECTORY
set -euo pipefail
mkdir "$1"
out=$(cd "$1" && pwd)
cd "$(dirname "$0")"
python3 -B example.py | diff -u example.txt -
python3 -B false_paths.py 7 8 | diff -u trials.txt -
{ python3 -B blocks.py 50/47 1 2 3 4; python3 -B blocks.py 16/15 1 2 3 4; } | diff -u blocks.txt -
for name in qphases phasebits30 six River; do
  expected=$name
  if [[ "$name" == River ]]; then expected=river; fi
  c++ -std=c++17 -O3 "$name.cpp" -o "$out/$name"
  "$out/$name" | diff -u "$expected.txt" -
  echo "$name passed"
done
python3 -B teststream.py | diff -u teststream.txt -
echo 'All output tables reproduced.'
