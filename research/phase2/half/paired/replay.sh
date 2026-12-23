#!/usr/bin/env bash
# bash replay.sh BUILT_KIT_CHECKOUT EMPTY_OUTPUT_DIRECTORY
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
dst=$(cd "$2" && pwd)
cd "$here"
bash verify.sh "$kit" "$dst/lean"
for f in threshold capacity blocks; do
    "${CXX:-c++}" -std=c++20 -O3 -Wall "$f.cpp" -o "$dst/$f"
    "$dst/$f" > "$dst/$f.txt"
done
for f in founders predict readout timing persistent cycle; do
    python3 -B "$f.py" > "$dst/$f.txt"
done
cd "$dst"
python3 - <<'PY'
from pathlib import Path
import re
def read(s):return Path(s+'.txt').read_text()
a,b,c=[read(s) for s in ('readout','timing','threshold')]
rows=[[int(v) for v in r.split()] for r in a.splitlines()[1:]]
times=[[int(v) for v in r.split()] for r in b.splitlines()[1:]]
vertices=[tuple(map(int,r)) for r in re.findall(r'm=(\d+) n=\d+ reachable=(\d+) max=(\d+)',c)]
assert rows[-1]==[21,33,28,55,277538]
assert vertices==[(m,v,d) for m,d,h,r,v in rows] and len(vertices)==21
assert all(t[:2]==[m,h] and t[2]==t[3]==(h+int(m in (6,7,8))) for (m,d,h,r,v),t in zip(rows,times))
assert len(times)==21 and c.endswith('PASS\n')
assert 'min 6005' in read('blocks').splitlines()[-2]
assert '129177134' in read('capacity')
print('Both enumerations agree. Direct founders and timing checks passed.')
PY
shasum -a 256 *.txt
