#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for unit in allspacings replay initial verify basin depth gate gatecheck; do
    "${CXX:-c++}" -O3 -std=c++20 "$unit.cpp" -o "$work/$unit"
done
for unit in allspacings initial verify basin depth; do
    "$work/$unit" >"$work/out"
    diff -u "$unit.txt" "$work/out"
    echo "$unit PASS"
done
cut -d' ' -f1-5 allspacings.txt >"$work/totals"
"$work/replay" | diff -u "$work/totals" -
echo "second prefix enumeration PASS"
for unit in clocks lift terminal audit; do
    python3 "$unit.py" >"$work/out"
    diff -u "$unit.txt" "$work/out"
    echo "$unit PASS"
done
# Check the compiled physical strip bound with an independently oriented table.
"$work/gate" 24 "$work/g24"
shasum -a 256 "$work/g24"
"$work/gatecheck" "$work/g24" | diff -u gatecheck.txt -
python3 integer.py "$work/g24" | diff -u integer.txt -
echo "gate inclusion and integer weights PASS"
if [[ ${1:-} == --full ]]; then
    for unit in rings seam forcing ancestry; do
        python3 "$unit.py" >"$work/out"
        diff -u "$unit.txt" "$work/out"
        echo "$unit PASS"
    done
    python3 seven.py 112 500000 | diff -u seven.txt -
    for w in 6 10 12 14 16 18 20 22 24; do
        "$work/gate" "$w" "$work/g$w" >>"$work/strips"
        python3 rate.py "$work/g$w" >>"$work/rates"
    done
    diff -u gate.txt "$work/strips"
    diff -u rate.txt "$work/rates"
    python3 prefactor.py "$work/g24" 1097 | diff -u prefactor.txt -
    echo "exploratory runs PASS (including recorded UNKNOWNs)"
fi
