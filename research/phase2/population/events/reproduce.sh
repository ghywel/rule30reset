#!/usr/bin/env bash
# Run in a fresh directory for all generated data.
set -euo pipefail
kit=$(cd "${1:?pass the built kit directory}" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
shasum -a 256 -c hashes.txt
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra seed.cpp -o "$work/seed"
"$work/seed" 1048576 > "$work/strip"
for pair in words:census patterns:patterns verify_min:mincheck; do
    python3 "${pair%:*}.py" "$work/strip" > "$work/${pair#*:}"
    diff -u "${pair#*:}.txt" "$work/${pair#*:}"
done
python3 pressure.py "$work/strip" > "$work/pressure"
# The solver is free to choose another minimising launch. Replay is in pressure.py.
diff -u <(sed 's/ east .*//' pressure.txt) <(sed 's/ east .*//' "$work/pressure")
python3 examples.py "$work/strip" > "$work/examples.json"
bash verify.sh "$kit" "$work/lean" > "$work/verified"
diff -u verified.txt "$work/verified"
echo "Strip, words, patterns, sharp minima and Lean checks agree."
