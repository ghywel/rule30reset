#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -f "$out/periodic" "$out/wave2382" && rmdir "$out"' EXIT
python3 steer.py
python3 check_strips.py
for program in periodic wave2382; do
    c++ -Wall -Wextra -std=c++20 -O3 "$program.cpp" -o "$out/$program"
    "$out/$program"
done
