#!/usr/bin/env bash
# bash reproduce.sh NEW_OUTPUT_DIRECTORY [EXTEND.COLS [M306_QUAD_DIRECTORY]]
# With no data arguments, regenerate all four data files.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
cols=${2:-"$out/extend.cols"}
quad=${3:-"$out"}
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
if (( $# < 2 )); then
  c++ -std=c++17 -O3 -pthread "$here/../returning/tile.cpp" -o "$out/tile"
  "$out/tile" 12583168 2 > "$cols"
fi
if (( $# < 3 )); then
  c++ -std=c++17 -O3 "$here/../entrance/quad.cpp" -o "$out/quad"
  "$out/quad" 1048576 0 "$quad/seed.quad"
  "$out/quad" 1048576 1 "$quad/ctrl1.quad"
  "$out/quad" 1048576 2 "$quad/ctrl2.quad"
fi
python3 -I "$here/census.py" "$cols" "$quad" > "$out/census.txt"
diff -u "$here/census.txt" "$out/census.txt"
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/marker_cert.cpp" -o "$out/marker_cert"
"$out/marker_cert" > "$out/marker.bin" 2> "$out/size.tsv"
cd "$out"
{
  shasum -a 256 marker.bin
  python3 -I "$here/check_marker.py" marker.bin
  python3 -I "$here/marker_sharp.py"
  python3 "$here/mean_sharp.py"
  python3 -I "$here/after33.py"
  python3 "$here/two_returns.py"
  python3 "$here/separated.py"
  python3 -I - <<'PY'
from pathlib import Path
b = bytearray(Path("marker.bin").read_bytes())
# Mark a retained one-cell window as if it could certify a five-cell event.
b[0] &= 192
Path("broken.bin").write_bytes(b)
PY
  if python3 -I "$here/check_marker.py" broken.bin > broken.log 2>&1; then
    echo "Accepted broken certificate" >&2
    exit 1
  fi
  grep -q 'ValueError: invalid recurrence certificate' broken.log
  echo 'Rejected a false one-cell certificate'
} | tee results.txt
diff -u "$here/results.txt" results.txt
