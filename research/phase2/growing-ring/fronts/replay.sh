#!/bin/sh
# replay.sh OUT : the numbers of README.md into the new directory OUT, about 4 seconds. speed.txt holds the table to T = 72.
set -e
cd "$(dirname "$0")"; mkdir "$1"; o=$(cd "$1" && pwd)
clang++ -O3 -march=native -std=c++17 -pthread light.cpp -o "$o/light"
clang++ -O3 -march=native -std=c++17 -pthread tails.cpp -o "$o/tails"
clang++ -O3 -march=native -std=c++17 -pthread tight.cpp -o "$o/tight"
python3 -I speed.py > "$o/1" &
python3 -I speed.py 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 > "$o/2" &
python3 -I speed.py 42 46 > "$o/3" &
python3 -I light.py 4 8 16 32 64 > "$o/4" &
python3 -I seed.py 1500 > "$o/6" &
python3 -I seam.py > "$o/7" &
python3 -I picture.py "$o/fronts.svg" &
python3 -I tight.py 45 | tail -2 > "$o/10" &
wait
"$o/light" 200000000 128 | grep complete | sed 's/, [0-9.]* s$//' > "$o/5"
"$o/tails" 1 17 400 > "$o/8"
"$o/tight" 45 | tail -2 > "$o/9"
cat "$o/1" "$o/2" "$o/3" "$o/4" "$o/5" "$o/6" "$o/7" "$o/8" "$o/9" "$o/10" > "$o/replay.txt"
cmp "$o/fronts.svg" fronts.svg
cmp "$o/2" speed.txt 2>/dev/null || head -20 speed.txt | cmp - "$o/2"
[ ! -f replay.txt ] || cmp "$o/replay.txt" replay.txt
echo same
