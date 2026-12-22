#!/usr/bin/env bash
# Run with the path to a complete build of kit main 2957f30.
set -euo pipefail
kit=$(cd "${1:?pass the built kit directory}" && pwd)
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
shasum -a 256 -c hashes.txt
for prog in lang cert seedstrip; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$prog.cpp" -o "$work/$prog"
done
"$work/lang" 22 > "$work/min22.txt" 2> "$work/counts.txt"
cmp min22.txt "$work/min22.txt"
diff -u counts.txt "$work/counts.txt"
"$work/seedstrip" 1048576 512 > "$work/strip"
[[ $(shasum -a 256 "$work/strip" | cut -c1-64) == ff6861cfef7479fca705eb5c89c26bea508d5e604d04cf8d5c0a5b30700fb5e1 ]]
"$work/cert" seed min22.txt "$work/strip" 512 1048576 400 > "$work/seed.txt" 2> /dev/null
diff -u seed.txt "$work/seed.txt"
"$work/cert" starts min22.txt 22 450 > "$work/starts.txt" 2> /dev/null
diff -u starts.txt "$work/starts.txt"
"$work/cert" random min22.txt 300 1200 260 > "$work/random.txt" 2> /dev/null
diff -u random.txt "$work/random.txt"
"$work/cert" radius min22.txt 26 > "$work/radius.txt" 2> /dev/null
diff -u radius.txt "$work/radius.txt"
python3 -I crosscheck.py min22.txt > "$work/crosscheck.txt"
diff -u crosscheck.txt "$work/crosscheck.txt"
python3 -I gaps.py min22.txt > "$work/gaps.txt"
diff -u gaps.txt "$work/gaps.txt"
bash verify.sh "$kit" "$work/lean" | tee "$work/verified.txt"
diff -u verified.txt "$work/verified.txt"
echo "Windows, certificates, cross-checks and kernel checks agree."
