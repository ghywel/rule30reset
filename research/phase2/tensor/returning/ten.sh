#!/usr/bin/env bash
# bash ten.sh NEW_OUTPUT_DIRECTORY [EXISTING_TICK_FILE]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
if [[ $# == 2 ]]; then
  file=$2
else
  file=$out/ticks.cols
  c++ -O3 -std=c++17 -pthread "$here/tile.cpp" -o "$out/tile"
  "$out/tile" 12582912 4 > "$file"
fi
python3 - "$file" <<'PY'
import hashlib,sys
from pathlib import Path
data=Path(sys.argv[1]).read_bytes()
if hashlib.sha256(data).hexdigest()!='4b5feec1b531200b2727e9cd662e67771551dbae273e8d06ea31b201300c12d9':
    sys.exit('Wrong input')
if hashlib.sha256(data[:4*1048576]).hexdigest()!='98267f93a9d563755a800d81c6c64e42fd977013fb293fc32c26c8d0720f7595':
    sys.exit('Failure to match M304')
PY
c++ -O3 -std=c++17 "$here/direct.cpp" -o "$out/direct"
"$out/direct" "$file"
c++ -O3 -std=c++17 "$here/cover.cpp" -o "$out/cover"
"$out/cover" "$file" | diff -u "$here/cover.txt" -
c++ -O3 -std=c++17 "$here/pair.cpp" -o "$out/pair"
"$out/pair" "$file" "$out/pairs.tsv"
python3 - "$out/pairs.tsv" <<'PY'
import hashlib,sys
from pathlib import Path
if hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest()!='cbcf87280cd4097df773f034765354ca2f057aea2001f9d3fa7b6dafb27200cd':
    sys.exit('Unexpected witness table')
PY
python3 -B "$here/frontier.py" "$file" | diff -u "$here/frontier.txt" -
c++ -std=c++17 -O3 "$here/rows.cpp" -o "$out/rows"
"$out/rows" "$here/frontier.txt" | diff -u "$here/rows.txt" -
echo 'Witness table and 11-step candidates checked.'
