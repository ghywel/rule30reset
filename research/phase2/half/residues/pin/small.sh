#!/usr/bin/env bash
# Reproduce the single common record theorem in a new output directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "${1:?Choose a new output directory}"
cd "$1"
export PYTHONDONTWRITEBYTECODE=1
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "$here/strip.cpp" -o strip
./strip > strip.txt
diff -u "$here/strip.txt" strip.txt
python3 "$here/verify.py" strategy-1-1.txt > pin.txt
diff -u "$here/pin.txt" pin.txt
python3 "$here/quartet.py" > quartet.txt
diff -u "$here/quartet.txt" quartet.txt
cat pin.txt quartet.txt
