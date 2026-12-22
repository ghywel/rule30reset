"""Finite controls for the fourteen-window obstruction, first bit at +1.
Usage: python3 splice.py path/to/research/phase2/tensor/schedule
"""
import sys
from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout

import numpy as np

sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from late_entry import graph

if not __debug__:
    raise SystemExit("assertions required")
with redirect_stdout(StringIO()):
    A = set(map(int, np.flatnonzero(graph()[0])))
M = "1001001000000000101000000000"
templates = [(M+M)[i:i+28] for i in range(28)] + ["0"*28]
cases = [
  (4376908629123008917481190333061586491749648110879221399,18,17),
  (284996280115403268627828848705356802667651187268518817464,2,5),
]
for x,p,q in cases:
    row = [(x>>j)&1 for j in range(168+20)]
    assert x.bit_length() <= len(row)
    samples = ""
    for tick in range(169):
        if tick%4 == 0:
            assert sum(c<<j for j,c in enumerate(row[:20])) in A
            samples += str(row[0])
        parent = [int(tick%4 != 0)] + row
        row = [(30 >> (4*a+2*b+c))&1 for a,b,c in zip(parent,parent[1:],parent[2:])]
    good = [(s, templates.index(samples[s:s+28])) for s in range(16)
            if samples[s:s+28] in templates]
    assert good == [(0,p),(15,q)]
    assert samples[14] != samples[42]
    print("seed",x,"inside A for 43 samples",samples,"successful starts and local phases",good)
