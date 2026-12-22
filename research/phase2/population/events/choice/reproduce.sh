#!/usr/bin/env bash
# Run from any directory. The kit should be built at 2957f30.
set -euo pipefail
kit=$(cd "${1:?supply a built Rule30PrizeKit checkout}" && pwd)
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
shasum -a 256 -c hashes.txt
bash verify.sh "$kit" "$tmp/lean" > "$tmp/verified.txt"
diff -u verified.txt "$tmp/verified.txt"
for unit in ../west/seedstrip exact gaps/check; do
  c++ -O3 -std=c++17 -Wall -Wextra -Werror "$unit.cpp" -o "$tmp/${unit##*/}"
done
"$tmp/seedstrip" 1048575 128 > "$tmp/strip"
echo "58b1fd0d7a857fe51a5bb917d35b7700cb201a0a0a6d08836aa90c30bccf6112  $tmp/strip" | shasum -a 256 -c -
"$tmp/exact" < "$tmp/strip" > "$tmp/exact.txt"
python3 -I census.py "$tmp/strip" > "$tmp/census.txt"
python3 -I density.py > "$tmp/density.txt"
"$tmp/check" > "$tmp/checked.txt"
for stem in exact census density; do diff -u "$stem.txt" "$tmp/$stem.txt"; done
diff -u gaps/checked.txt "$tmp/checked.txt"
python3 gaps/audit.py "$tmp/check" > "$tmp/audit.txt"
diff -u gaps/audit.txt "$tmp/audit.txt"
echo 'Kernel replay, seed bounds, density and gap certificates agree.'
