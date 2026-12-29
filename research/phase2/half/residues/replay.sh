#!/usr/bin/env bash
# Run from any directory. Optional first argument is a Rule30PrizeKit checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=${1:-"$here/../../../../Rule30PrizeKit"}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$here"
export PYTHONDONTWRITEBYTECODE=1
for name in certificate check return_test crop third embed events synth direct blocks; do
  python3 "$name.py" > "$out/$name"
  wanted="$name"
  if [[ "$name" == return_test ]]; then wanted=return; fi
  diff -u "$wanted.txt" "$out/$name"
  echo "$name OK"
done
bash verify.sh "$kit" "$out/lean" > "$out/verification"
diff -u VERIFY.txt "$out/verification"
cat "$out/verification"
