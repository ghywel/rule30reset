#!/bin/bash
# Replay this finite M5 experiment. Keep traces, compiled tools and checkpoints outside git.
set -euo pipefail
cd "$(dirname "$0")"
D="${WEST_ANE_DIR:-$HOME/.local/share/rule30/west-ane-r306}"
mkdir -p "$D"
D="$(cd "$D" && pwd)"
export VECLIB_MAXIMUM_THREADS=2 OPENBLAS_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
if [[ ! -x "$D/venv/bin/python" ]]; then
    uv venv --python 3.12 "$D/venv"
fi
PY="$D/venv/bin/python"
uv pip install --python "$PY" numpy==2.2.6 coremltools==9.0
"$PY" verify.py
c++ -std=c++17 -O3 -Wall -Wextra zprofile.cpp -o "$D/zprofile"
c++ -std=c++20 -O3 -Wall -Wextra check_groups.cpp -o "$D/check_groups"
"$D/zprofile" --self-test
if [[ ! -f "$D/rows.bin" ]]; then
    c++ -std=c++17 -O3 rows.cpp -o "$D/rows"
    "$D/rows" 1048576 > "$D/rows.tmp"
    mv "$D/rows.tmp" "$D/rows.bin"
fi
if [[ ! -f "$D/extend.cols" ]]; then
    c++ -std=c++17 -O3 -pthread ../returning/tile.cpp -o "$D/tile"
    nice -n 12 "$D/tile" 12583168 2 > "$D/extend.tmp"
    mv "$D/extend.tmp" "$D/extend.cols"
fi
# Check the exact data before running the models.
(cd "$D" && shasum -a 256 --check) <<'EOF'
5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604  extend.cols
bf90c242a61938d2d377764035353a7cf8e6df1979b858d0035a538828876b22  rows.bin
EOF
temp="$(mktemp -d "$D/replay.XXXXXXXX")"
trap 'rm -rf "$temp"' EXIT
"$D/zprofile" "$D/extend.cols" 4096 16384 131072 262144 524288 1048576 2097152 4194304 8388608 12582912 \
     --profile "$temp/hard.tsv" --min-bonus 17 > "$temp/snapshots.tsv"
"$D/zprofile" "$D/extend.cols" 12583168 | tail -1 >> "$temp/snapshots.tsv"
"$D/zprofile" --groups "$D/extend.cols" 12582912 > "$temp/groups.tsv"
"$D/check_groups" "$D/extend.cols" > "$temp/group-check.txt"
"$PY" check_zprofile.py "$D/extend.cols" "$temp" > "$temp/last-row.txt"
for result in hard.tsv snapshots.tsv groups.tsv group-check.txt last-row.txt; do
    diff -u "$result" "$temp/$result"
    cp "$temp/$result" "$D/"
done
cat "$D/last-row.txt"
if [[ ! -f "$D/models/fitting.json" ]]; then
    if [[ -e "$D/models" ]]; then echo 'Incomplete model folder. Use a fresh WEST_ANE_DIR.' >&2; exit 1; fi
    "$PY" models.py "$D/rows.bin" "$temp/models"
    mv "$temp/models" "$D/models"
fi
swiftc -parse-as-library -O Plan.swift -o "$D/plan"
for name in trace cone; do
    "$D/plan" "$D/models/$name.mlpackage" > "$D/$name.plan.json"
done
"$PY" hunt.py "$D" "$@"
