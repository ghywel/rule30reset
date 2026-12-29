#!/usr/bin/env bash
# Run here with, for example, ./replay.sh 7. No generated files in the tree.
set -euo pipefail
threads=${1:-4}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
for f in census triples cost front ranked audit halves; do
  "${CXX:-c++}" -std=c++17 -Wall -Wextra -O3 -pthread "$f.cpp" -o "$work/$f"
done
for f in census triples cost front ranked; do
  "$work/$f" "$threads" >"$work/$f.txt"
  case "$f" in
    cost) grep -v '^hist ' "$work/cost.txt" | diff -u cost.txt - ;;
    front) diff -u history.txt "$work/front.txt"
      diff -u <(grep '^hist 32 ' "$work/cost.txt") <(grep '^hist 32 ' "$work/front.txt") ;;
    *) diff -u "$f.txt" "$work/$f.txt" ;;
  esac
  echo "$f passed"
done
python3 scalar.py
python3 evidence.py
for p in 1 2 4 8 16 32;do "$work/halves" "$p" "$((2*p))";done >"$work/half1"
"$work/audit" >"$work/audit.txt"
diff -u <(grep '^  ' "$work/half1" | sort) <(grep '^  ' "$work/audit.txt" | sort)
python3 probe.py 16 >"$work/probe.log"
for pair in pulses:short stretch:stretch repeat:repeat seed:seed shared:shared windows:windows interior:interior glue:glue; do
  python3 "${pair%:*}.py" >"$work/${pair#*:}"
done
python3 - "$work" <<'PY'
import hashlib,sys,pathlib
for line in pathlib.Path('checksums.txt').read_text().splitlines():
    expected,f=line.split()
    sha=hashlib.sha256((pathlib.Path(sys.argv[1])/f).read_bytes()).hexdigest()
    assert sha==expected,(f,sha,expected)
    print(f,'passed')
PY
