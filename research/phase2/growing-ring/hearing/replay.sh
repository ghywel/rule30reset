#!/bin/sh
# replay.sh OUT: every computation on this page except the Lean check, written into the new directory OUT.
# About a minute on ten cores. Compare with: for f in OUT/*.txt; do diff $f .; done
set -e
here=$(cd "$(dirname "$0")" && pwd); mkdir "$1"; out=$(cd "$1" && pwd); cd "$out"; mkdir bin
for f in lanes wall feeds additions; do c++ -O3 -march=native -std=c++17 -o bin/$f "$here/$f.cpp" & done; wait
python3 -I "$here/replay.py" > replay.txt &
python3 -I "$here/picture.py" growths.png > /dev/null &
bin/additions 11 > additions.txt &
i=0
for a in "14 0111" "28 0111" "40 00111" "42 0111" "56 0111" "36 011 3000000" "52 01011 30000000" "52 01111 30000000"; do
  i=$((i+1)); bin/wall $a > wall.$i &
done
wait
cat wall.[1-8] > wall.txt; rm wall.[1-8]
{ bin/feeds 1 7 12 1000 450; bin/feeds 8 11 10 1000 450; } > feeds.txt
bin/lanes 2 63 9 > lanes.txt
