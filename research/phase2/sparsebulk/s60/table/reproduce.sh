#!/bin/sh
# claudeM5 (S60, M349): rebuild the data module Rule30Certificates.GateCover from nothing, in a new directory OUT. About two minutes, 3.5 GB.
# usage: reproduce.sh OUT [quick]    quick starts from the stored automaton25.txt
set -e
here=$(cd "$(dirname "$0")" && pwd); mkdir "$1"; cd "$1"; sym=$here/../review/symbolic.cpp; [ -f "$sym" ] || sym=$here/symbolic.cpp
c++ -O3 -std=c++20 "$sym" -o symbolic
if [ "$2" = quick ]; then cp "$here/automaton25.txt" .; else
  c++ -O3 -std=c++20 "$here/gatef.cpp" -o gatef; c++ -O3 -std=c++20 -pthread "$here/merge.cpp" -o merge
  ./gatef 25 strip25 -1; ./merge strip25 automaton25.txt 1.0960 4; cmp automaton25.txt "$here/automaton25.txt"
fi
./symbolic 25 automaton25.txt diagram 16; python3 "$here/gen.py" diagram GateCover.lean; shasum -a 256 GateCover.lean
echo "e4469cdf520b26ea2cc8fd6ff332b2107b4e7df39b4792f67141250f530c0668  expected"
