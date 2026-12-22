"""Second check of the schedule exclusions with unbounded integers and sets.
Uses the independent NumPy enumeration of A in late_entry.py. No C++ output
or precomputed data is read. Run without Python's -O switch.
"""
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from itertools import product

import numpy as np
from late_entry import graph

if not __debug__:
    raise SystemExit("assertions are required")


def four(x):
    # Rule 30 has black entries 001, 010, 011 and 100.
    for drive in (0, 1, 1, 1):
        a, b, c = 2*x + drive, x, x//2
        x = (~a & (b | c)) | (a & ~b & ~c)
    return x


def rotations(s):
    return {s[j:] + s[:j] for j in range(len(s))}


def words(a):
    out = {x: {four(x + (t << 20)) % 2**20 for t in range(16)} & a for x in a}

    @lru_cache(None)
    def extend(s):
        return frozenset().union(*(out[x] for x in s))

    paths = {'': frozenset(a)}
    for _ in range(28):
        grown = {}
        for start, xs in paths.items():
            for bit in [0, 1]:
                part = frozenset(x for x in xs if x % 2 == bit)
                if part:
                    grown[start+str(bit)] = extend(part)
        paths = grown
    return set(paths)


def exclude(bits, target):
    if any(bits[j:j+28] not in lang for j in range(len(bits)-27)):
        return
    layer = [initial[c] for c in bits]
    for _ in range(25):
        for i in range(len(bits)-1):
            w, rows = layer[i]
            v, opts = layer[i+1]
            while w < 85 and (w < 24 or 2*len(rows) < target):
                rows = rows | {x + 2**w for x in rows}
                w += 1
            image = {x: four(x) % 2**(w-4) for x in rows}
            if w-4 < v:
                power = 2**(w-4)
                common = set(image.values()) & {y % power for y in opts}
                layer[i] = w, {x for x,y in image.items() if y in common}
                layer[i+1] = v, {y for y in opts if y % power in common}
            else:
                power = 2**v
                valid = {x for x,y in image.items() if y % power in opts}
                layer[i] = w, valid
                layer[i+1] = w-4, {image[x] for x in valid}
            if not layer[i][1]:
                return
        for i in reversed(range(len(bits)-1)):
            w, rows = layer[i]
            v, opts = layer[i+1]
            power = 2**min(v,w-4)
            acceptable = {y % power for y in opts}
            layer[i] = w, {x for x in rows if four(x) % power in acceptable}
            if not layer[i][1]:
                return
    raise AssertionError(bits)


with redirect_stdout(StringIO()):
    a = set(map(int, np.flatnonzero(graph()[0])))
initial = {str(k): (20, {x for x in a if x % 2 == k}) for k in [0,1]}
lang = words(a)
white = '0'*28
pattern = ''.join('1' if i in {0,3,6,16,18} else '0' for i in range(28))
templates = {white} | rotations(pattern)
classes = {min(rotations(w)) for w in lang if rotations(w) <= lang}
assert len(lang) == 3253 and len(classes) == 22 and templates <= lang
print('A, words and rotation classes including white',len(a),len(lang),len(classes),flush=True)
for w in sorted(classes-templates):
    q = w.lstrip('0') + '0'*w.index('1')
    hard = q.startswith('1001001001')
    if hard:
        q = q[13:]+q[:13]
    budget = 6000 if hard else (2400 if q=='1001'+'0'*24 else 800)
    exclude((q*4)[:101], budget)
    print('excluded',q,flush=True)
d,overlap = [],[]
for p,q in product(templates,repeat=2):
    if p == q:
        continue
    if p!=white and q!=white:
        d.append(sum(x!=y for x,y in zip(p,q)))
    overlap.append(next(i for i in range(28) if p[i]!=q[i]))
assert min(d)==6 and max(overlap)==13
n = 0
for p,h in product(sorted(templates),range(28)):
    if p==white and h in (2,3):
        continue
    q = ''.join(str(int(c) ^ int(i in {0,h})) for i,c in enumerate(p))
    exclude(3*p+q, 600)
    n += 1
assert n == 810
exclude('0'*24 + '1' + white, 2600)
for h in [2,3]:
    q = '1'+'0'*(h-1)+'1'+'0'*(27-h)
    for r in [q,white]:
        exclude(2*white+2*q+r,2600)
print('Departures excluded',n,'minimum phase distance',min(d),'longest common prefix',max(overlap))
