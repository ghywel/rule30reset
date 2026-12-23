#!/usr/bin/env bash
# bash replay.sh BUILT_KIT_CHECKOUT EMPTY_OUTPUT_DIRECTORY
set -euo pipefail
kit=$(cd "$1" && pwd)
mkdir -p "$2"
dst=$(cd "$2" && pwd)
cd "$(dirname "$0")"
shasum -a 256 *.py *.cpp *.lean *.sh ../{White.lean,founders.py,readout.py}
bash verify.sh "$kit" "$dst/lean"
"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra drives.cpp -o "$dst/drives"
"$dst/drives" > "$dst/drives.txt" 2> "$dst/stats.txt"
cat "$dst/stats.txt"
for s in report controls; do
    python3 -B "$s.py" "$dst/drives.txt"
done
for s in seed boundary examples reset; do
    PYTHONPATH=.. python3 -B "$s.py"
done
cd "$dst"
shasum -a 256 drives.txt stats.txt
