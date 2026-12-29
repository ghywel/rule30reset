#!/usr/bin/env bash
# Usage: bash replay.sh EMPTY_OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?Choose a new output directory for the tables}
mkdir "$out"
cd "$out"
export PYTHONDONTWRITEBYTECODE=1
for name in strip fast referee launch confirm sync bridges; do
  "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "$here/$name.cpp" -o "$name"
done
./strip > strip.txt
diff -u "$here/strip.txt" strip.txt
python3 "$here/verify.py" strategy-1-1.txt > pin.txt
diff -u "$here/pin.txt" pin.txt
./fast 26 12 > fast.txt
diff -u "$here/fast.txt" fast.txt
mv fast-26-12 promises-26-12-1
python3 "$here/enter.py" 26 12 1
diff -u "$here/enter.txt" enter.txt
./referee > report.txt
diff -u "$here/report.txt" report.txt
./launch > launch.txt
diff -u "$here/launch.txt" launch.txt
./confirm > confirm.txt
diff -u "$here/confirm.txt" confirm.txt
python3 "$here/drive.py" > drive.txt
diff -u "$here/drive.txt" drive.txt
cat pin.txt report.txt confirm.txt drive.txt
./sync > sync.txt 2> sync.log
diff -u "$here/sync.txt" sync.txt
./bridges > loops.txt 2> bridges.log
diff -u "$here/loops.txt" loops.txt
python3 "$here/quartet.py" > quartet.txt
diff -u "$here/quartet.txt" quartet.txt
cat quartet.txt
python3 "$here/compare.py" > compare.txt
diff -u "$here/compare.txt" compare.txt
tail -2 compare.txt
