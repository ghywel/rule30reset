#!/usr/bin/env bash
# From any directory, pass a built Rule30PrizeKit and an unused scratch directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
test ! -e "$out/verified.txt"
cd "$here"
shasum -a 256 -c hashes.txt
for job in check_jump audit contrasts events decode seed local horizon strip; do
  python3 -IB "$job.py" "$kit" > "$out/$job.txt"
  diff -u "$job.txt" "$out/$job.txt"
  echo "$job reproduced"
done
bash verify.sh "$kit" "$out/lean" > "$out/verified.txt"
diff -u verified.txt "$out/verified.txt"
cat "$out/verified.txt"
bash verify-strip.sh "$kit" "$out/strip" > "$out/verified-strip.txt"
diff -u verified-strip.txt "$out/verified-strip.txt"
cat "$out/verified-strip.txt"
