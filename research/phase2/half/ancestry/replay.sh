#!/usr/bin/env bash
# bash replay.sh OUTPUT_DIRECTORY
set -euo pipefail
mkdir -p "$1"
out=$(cd "$1" && pwd)
cd "$(dirname "$0")"
for program in pairs verify depth singles search front; do
  c++ -std=c++17 -O3 "$program.cpp" -o "$out/$program"
done
python3 seed.py > "$out/seed"
for program in pairs verify depth; do
  "$out/$program" < "$out/seed" > "$out/$program.txt"
  diff -u "$program.txt" "$out/$program.txt"
done
"$out/singles" < "$out/seed" > "$out/singles.txt"
"$out/search" 10 4200 0 < "$out/singles.txt" > "$out/search.txt"
grep -x '14 at 19567 22810 42866 86802' "$out/search.txt"
python3 charge.py > "$out/charge.txt"
diff -u charge.txt "$out/charge.txt"
for doc in empty masks; do
  sed -n '/^```python$/,/^```$/p' "$doc.md" | sed '1d;$d' > "$out/$doc.py"
  test -s "$out/$doc.py"
  python3 "$out/$doc.py"
done
echo 'Finite replays agree'
