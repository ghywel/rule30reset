#!/usr/bin/env bash
# Run with the path to a complete build of kit main a1afb9a.
set -euo pipefail
kit=$(cd "${1:?pass the built kit directory}" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
shasum -a 256 -c hashes.txt
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror ../seed.cpp -o "$work/seed"
"$work/seed" 1048576 > "$work/strip"
[[ $(shasum -a 256 "$work/strip" | cut -c1-64) == 5a88b8d3753ba010bd19dd40c3a8d74dc0d46446f7dcd680634423fec4acb179 ]]
for mod in ambiguity doubles; do
    python3 "$mod.py" > "$work/$mod"
    diff -u "$mod.txt" "$work/$mod"
done
python3 test.py "$work/strip" > "$work/test"
diff -u test.txt "$work/test"
python3 wordcheck.py "$work/strip" "$work/words.csv" > "$work/wordcheck"
diff -u wordcheck.txt "$work/wordcheck"
cmp words.csv "$work/words.csv"
python3 switches.py "$work/strip" > "$work/switches"
diff -u switches.txt "$work/switches"
python3 audit.py "$work/strip" words.csv > "$work/audit"
diff -u audit.txt "$work/audit"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror enclose.cpp -o "$work/enclose"
"$work/enclose" words.csv
bash verify.sh "$kit" "$work/lean" | tee "$work/verified"
diff -u verified.txt "$work/verified"
echo "Forecasts, certificates, word census, and kernel checks agree."
