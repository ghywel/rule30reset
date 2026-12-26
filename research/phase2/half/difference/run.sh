#!/bin/sh
# Offline 26 December 2026 census. The second path must be a fresh scratch directory.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
data=$(cd "$1" && pwd)
mkdir "$2"
cd "$2"
export PYTHONDONTWRITEBYTECODE=1
c++ -O3 -Wall -std=c++20 "$src/replay.cpp" -lsqlite3 -lz -o replay
c++ -O3 -Wall -std=c++20 "$src/wheels.cpp" -o wheels
c++ -O3 -Wall -std=c++20 "$src/columns.cpp" -o columns
c++ -O3 -Wall -std=c++20 "$src/../thirds/local.cpp" -o local
./replay "$data/census.sqlite3" > replay.log
python3 "$src/../doubling/seed.py" > early
./wheels 2973040128 < early > wheels.txt
python3 "$src/analyse.py" "$data" > stats
python3 "$src/timing.py" > timing.txt
./columns 1048576 > columns.txt
python3 "$src/checks.py" > checks.txt
shasum -a 256 -c "$src/sha256.txt"
cat replay.log stats timing.txt checks.txt
