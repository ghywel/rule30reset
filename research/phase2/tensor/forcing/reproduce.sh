#!/usr/bin/env bash
# bash reproduce.sh NEW_OUTPUT_DIR [EXISTING_M304_SEED20_PREFIX]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
if [[ $# == 2 ]]; then
  prefix=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
else
  prefix=$out/seed20
  c++ -O3 -std=c++17 -pthread "$here/../splits/splits.cpp" -o "$out/splits"
  "$out/splits" 1048576 22 10 "$prefix"
fi
cd "$here"
python3 - "$prefix" <<'PY'
from pathlib import Path
import hashlib,sys
for suffix,digest in [
    ('.cols','98267f93a9d563755a800d81c6c64e42fd977013fb293fc32c26c8d0720f7595'),
    ('.rho','8909fd51fb51dd1d4edcfe32a08f1e05d8c30bddb300ae0562e18da7b786d2bb')]:
    if hashlib.sha256(Path(sys.argv[1]+suffix).read_bytes()).hexdigest()!=digest:
        sys.exit('Incorrect input '+suffix)
PY
for name in bill choices stretches; do
  c++ -O3 -Wall -Wextra -std=c++17 "$name.cpp" -o "$out/$name"
done
"$out/bill" "$prefix.cols" 1048576 | diff -u bill.txt -
"$out/choices" "$prefix.cols" | diff -u choices.txt -
"$out/stretches" "$prefix" | diff -u stretches.txt -
python3 -B control.py "$prefix.cols"
python3 -B recount-bill.py "$prefix.cols" bill.txt
python3 -B heard-count.py "$prefix.cols" | diff -u heard-count.txt -
python3 -B renewal.py
python3 -B return.py "$prefix.cols" | diff -u return.txt -
python3 -B primes.py | diff -u primes.txt -
python3 -B pressure_exact.py | diff -u pressure_exact.out -
python3 -B odd.py | diff -u odd.out -
echo 'All comparisons passed.'
