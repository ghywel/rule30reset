#!/bin/sh
# claudeM5: rebuild the computations of the first-split block in a fresh directory OUT.
# usage: sh reproduce.sh OUT        (needs clang++ with C++17 and python3; about two minutes on ten cores)
set -e
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
cd "$1"
clang++ -O3 -std=c++17 -o splits "$here/splits.cpp"
clang++ -O3 -std=c++17 -o census "$here/census.cpp"
./splits 131072 15 10 seed17
./splits 1048576 22 10 seed20
./census seed20 65536 24 22 > census16.txt
./census seed20 1048576 44 22 > census.txt
diff "$here/census.txt" census.txt && echo "census.txt reproduced"
python3 -I "$here/recount.py" seed17 seed20 census16.txt
