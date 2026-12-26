#!/bin/sh
# New scratch directory, downloaded Cappallo v2 gpu_main.log, optional saved row.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
cp "$2" "$1/gpu_main.log"
row=-
if [ "$#" -gt 2 ]; then
  row=$(cd "$(dirname "$3")" && pwd)/$(basename "$3")
fi
cd "$1"
export PYTHONDONTWRITEBYTECODE=1
python3 "$src/controls.py" > controls.txt
python3 "$src/online.py" > online.txt
python3 "$src/../doubling/seed.py" > early
check=-
if [ "$row" != - ]; then
    printf '510991aff3fac5419dfe6b71940ea9e0eb918044cbeed39800e43ea3c9348506  %s\n' "$row" | shasum -a 256 -c -
    c++ -O3 -Wall -std=c++20 "$src/prefix.cpp" -o prefix
    ./prefix 1356007424 "$row" > labels.bin
    check=labels.bin
fi
c++ -O3 -Wall -std=c++20 "$src/phase.cpp" -o phase
./phase "$check" < early > phase.txt
python3 "$src/direct.py" > direct.txt
python3 "$src/bounds.py" > bounds.txt
cat controls.txt online.txt direct.txt phase.txt bounds.txt
