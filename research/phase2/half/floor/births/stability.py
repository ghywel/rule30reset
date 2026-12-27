"""Finite implication from zero patch slack to the extremal patterns.

Uses the reviewed packet's table decoder and Rule 30 truth table.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise RuntimeError("assertions must be enabled")
packet = Path(__file__).resolve().parents[1] / 's65'
sys.argv[1:] = [str(packet / 'S65-packet-a.zip')]
with redirect_stdout(StringIO()):
    data = runpy.run_path(str(packet / 'release/packet-a/finite.py'))
interior, tight = data['interior'], data['tight']


def extend(box, offsets):
    return {(x+i,t+j) for x,t in box for i,j in offsets}


def check(A, rows):
    # Origin x denotes the westmost of the raw parent bits, one site before
    # the site's low bit. The entries of box are raw patch origins, too.
    box = {(0,0)}
    while True:
        w = len(next(iter(A)))
        trims = 0
        while True:
            prefix = {s[:-1] for s in A}
            suffix = {s[1:] for s in A}
            B = {s for s in A if s[:-1] in suffix and s[1:] in prefix}
            if A == B:
                break
            A = B
            box = extend(box, [(-1,0), (0,0), (1,0)])
            trims += 1
        print(f'  width {w}: {trims} trims, {len(A)} surviving')
        if len(A) == len(prefix) == len(suffix):
            break
        assert w < 24
        A = {r for s in A for pair in ('00','01','10','11')
             if (r := s+pair)[1:-1] in A and r[2:] in A and interior(r) in A}
        box = extend(box, [(0,0), (1,0), (2,0), (1,1)])

    # The overlaps now determine predecessors and successors uniquely.
    # For one step of real past, concatenate the three prior windows.
    while True:
        next_char = {s[:-1]: s[-1] for s in A}
        images = set()
        for s in A:
            r = s
            for _ in range(2):
                bit = next_char.get(r[-(w-1):])
                if bit is None:
                    break
                r += bit
            if len(r) == w+2:
                images.add(interior(r))
        if A <= images:
            break
        A &= images
        box = extend(box, [(0,0), (-1,-1), (0,-1), (1,-1)])
        print(f'  one more past tick: {len(A)} surviving')

    wanted = {(r*((w+len(r)-1)//len(r)+1))[i:i+w] for r in rows for i in range(len(r))}
    assert A == wanted
    assert len(A) == len({s[:-1] for s in A}) == len({s[1:] for s in A})
    print(f'  {len(A)} expected length-{w} factors, footprint size {len(box)}')
    for t in sorted({t for _,t in box}):
        xs = sorted(x for x,v in box if v==t)
        assert xs == list(range(xs[0], xs[-1]+1))
        print(f'  tick {t:2}: x={xs[0]}..{xs[-1]}')


check(tight(6, 6, 12, 25, 30, 31, 249), data['wave'])
check(tight(10, 8, 13, 28, 51, 41, 4040), data['ether'])
