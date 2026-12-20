#!/usr/bin/env bash
# Input directory from M305's reproduce.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -f "$out/exact"; rmdir "$out"' EXIT
c++ -std=c++17 -Wall -Wextra -O3 "$here/exact.cpp" -o "$out/exact"
for name in seed20 ctrl1 ctrl2;do
    echo "== $name"
    "$out/exact" "$1/$name.cols" 16384 65536 262144 1048448
done
