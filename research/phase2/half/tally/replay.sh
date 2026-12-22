#!/usr/bin/env bash
# bash replay.sh OUTPUT_DIR [PATH_TO_R364_ROWS_BIN PATH_TO_R307_EXTEND_COLS]
# A new directory triggers both censuses. Reuse an existing pair after a hash check.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
out=$(cd "$1" && pwd)
shift
if [[ $# == 2 ]]; then
  old="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
  cols="$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"
else
  [[ $# == 0 ]]
fi
cd "$out"
CXX=${CXX:-c++}
compile() { "$CXX" -O3 -std=c++17 -Wall -Wextra -Werror -pthread "$@"; }
compile "$here/bands.cpp" -o bands
compile -DSCALAR -DNO_SKIP "$here/bands.cpp" -o noskip
compile "$here/moduli.cpp" -o moduli
compile "$here/rank.cpp" -o rank-fast
compile -DPORTABLE "$here/rank.cpp" -o rank-no-arm
if [[ ! -e bands.bin ]]; then nice -n 10 ./bands 16777216 4 > bands.bin; fi
if [[ ! -e snapshot.bin ]]; then
  patch -s -o snapshot.cpp "$here/bands.cpp" < "$here/snapshot.patch"
  compile -DSNAPSHOT snapshot.cpp -o snapshot
  nice -n 10 ./snapshot 16777216 4 > snapshot.bin
fi
shasum -a256 bands.bin snapshot.bin context.bits
cmp context.bits "$here/context.bits"
nice -n 10 ./noskip 524288 1 > simple
head -c 8388608 bands.bin | cmp - simple
if [[ $# == 2 ]]; then
  python3 -I "$here/tally.py" bands.bin "$old" "$cols" > tally.txt
  diff -u "$here/tally.txt" tally.txt
else
  python3 -I "$here/tally.py" bands.bin > tally.txt
  tail -n +3 "$here/tally.txt" | diff -u - tally.txt
fi
nice -n 10 ./moduli 4096 < bands.bin > small.txt
nice -n 10 ./moduli 16777216 < bands.bin > moduli.txt
for mode in '' even; do
  for skip in 0 8388608; do
    nice -n 10 ./rank-fast 16777216 "$skip" $mode < bands.bin
  done
done > rank.txt
python3 -I "$here/check.py" bands.bin ./rank-fast ./rank-no-arm > check.txt
python3 -I "$here/future.py" bands.bin > future.txt
nice -n 10 python3 -I "$here/reach.py" bands.bin snapshot.bin context.bits > reach.txt
nice -n 10 python3 -I "$here/parent.py" > parent.txt
for f in moduli rank check future reach parent; do diff -u "$here/$f.txt" "$f.txt"; done
echo 'All census, boundary, rank and replacement checks passed.'
