#!/usr/bin/env bash
# bash reproduce.sh NEW_OUTPUT_DIRECTORY [EXTEND.COLS]
# Rebuilds the independent strip check (about 2.5 minutes, most of it the
# width-40 sharpness runs) and, given R307's 12,583,168-tick orbit file,
# the train measurement. The orbit file is checked by its SHA-256.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/budget.cpp" -o "$out/budget"
"$out/budget" > "$out/budget.txt"
diff -u "$here/budget.txt" "$out/budget.txt"
echo "strip check reproduced"
if (( $# >= 2 )); then
  python3 -I "$here/trainrun.py" "$2" > "$out/train.txt"
  diff -u "$here/train.txt" "$out/train.txt"
  echo "train measurement reproduced"
fi
