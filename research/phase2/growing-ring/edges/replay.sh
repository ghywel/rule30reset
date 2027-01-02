#!/bin/sh
# replay.sh OUT : the numbers of README.md into the new directory OUT, about a minute. The long runs (beside.txt, the searches at 9 and 12 cells, locks.cpp) are not repeated in full.
cd "$(dirname "$0")" || exit 1; mkdir "$1" || exit 1; o=$(cd "$1" && pwd)
for p in rings merge settle beside hunt habit cut locks; do clang++ -O3 -march=native -std=c++17 $p.cpp -o "$o/$p" || exit 1; done
python3 -I clocks.py > "$o/1" &
"$o/rings" 1:8 1:9 1:10 1:11 1:12 1:13 1:14 1:15 1:16 1:17 1:18 1:19 1:20 1:21 1:22 1:23 1:24 1:25 1:26 1:27 1:28 1:29 1:30 $(cat kit30.txt) > "$o/2" &
python3 -I locks.py words > "$o/3" &
python3 -I locks.py rings > "$o/4" &
python3 -I loops.py > "$o/5" &
"$o/merge" 16 22 16 > "$o/6" &
wait
python3 -I paces.py 12 100100000 > "$o/7" &
python3 -I paces.py 12 10100000000 > "$o/8" &
python3 -I paces.py 6 1000 11100 11100000 111000000 1011100000 100111110000 1000000 > "$o/9" &
python3 -I transfer.py 100 > "$o/10" &
"$o/settle" 01111111 6 6 2 > "$o/11"; "$o/settle" 00000011 12 12 2 >> "$o/11"; "$o/settle" 00000001 22 22 1 >> "$o/11"
"$o/locks" 10 13 10 > "$o/12"
python3 -I returns.py > "$o/14"
wait
for w in 0 1 2 3 5 8 12 20 40; do "$o/cut" $w 400000 1; done > "$o/13"
python3 -I picture.py "$o/clock.svg"; cmp "$o/clock.svg" clock.svg || exit 1
for i in 1 2 3 4 5 6 7 8 9 10 11 12 13 14; do cat "$o/$i"; done > "$o/replay.txt"
[ ! -f replay.txt ] || cmp "$o/replay.txt" replay.txt || exit 1
echo same
# measured, different from run to run
"$o/habit" 0000111010110111110011000101001 92 14 3 1; "$o/hunt" 10 3 1; "$o/hunt" 100100000000 3 1; "$o/hunt" 100100000 3 1; "$o/beside" 0011 3 1 20; "$o/beside" 01 3 1 20 700
