#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 strip.py | sed 's/ *$//' | diff -u strip.txt -
python3 extend.py | diff -u extend.txt -
python3 -I recheck.py | diff -u histories.txt -
python3 -I recheck.py --bare | diff -u recheck.txt -
python3 -I trace.py "$1" | diff -u trace.txt -
echo 'All five comparisons passed.'
