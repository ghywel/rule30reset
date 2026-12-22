"""claudeM5 (M326). Independent checks for the scoped read of R359, with explicit rows and the rule's own update.

usage: python3 -I scoped_read.py
"""
import random

import numpy as np

if not __debug__:
    raise SystemExit('assertions required')
M = '1001001000000000101000000000'
T = [(M + M)[i:i + 28] for i in range(28)] + ['0' * 28]
SIX = [0, 1, 4, 10, 13, 14]

# identify and ambiguous: fourteen readings settle the pattern, thirteen fail for one pair only.
pairs = [(p, q) for q in range(29) for p in range(q)]
assert not [1 for p, q in pairs if T[p][:14] == T[q][:14]]
assert [(p, q) for p, q in pairs if T[p][:13] == T[q][:13]] == [(5, 17)]
print('fourteen readings always identify a pattern; thirteen fail for rotations 5 and 17 only')

# splice: matches at j and j+15 with a slip between them.
found = []
for p in range(29):
    for q in range(29):
        if T[p][15:] == T[q][:13]:
            w = T[p] + T[q][13:]
            s = [i for i in range(15) if w[i] != w[i + 28]]
            if s:
                found.append((p, q, w))
                assert s == SIX and [i for i in range(16) if w[i:i + 28] in T] == [0, 15]
assert [f[:2] for f in found] == [(2, 5), (18, 17)]
print('the only short breaks are the local pairs (2, 5) and (18, 17), each with slips at', SIX)

# off15_or_splice on streams made of pattern pieces, short breaks and noise.
rng = random.Random(359)
slips = second = 0


def check(b):
    global slips, second
    good = [b[s:s + 28] in T for s in range(len(b) - 27)]
    for k in range(14, len(b) - 43):
        if b[k] == b[k + 28]:
            continue
        slips += 1
        run = any(not any(good[s:s + 15]) for s in range(k - 14, k + 2) if s + 15 <= len(good))
        brk = any(good[j] and good[j + 15] and not any(good[j + 1:j + 15])
                  and [i for i in range(15) if b[j + i] != b[j + i + 28]] == SIX
                  for j in range(k - 14, k + 1) if j + 15 < len(good))
        assert run or brk
        second += brk and not run


for _ in range(3000):
    b = ''.join((rng.choice(T) * 4)[r:r + rng.randrange(1, 60)] for r in [rng.randrange(28) for _ in range(rng.randrange(1, 5))])
    check((b + '0' * rng.randrange(30) + ''.join(rng.choice('01') for _ in range(rng.randrange(20)))).ljust(110, '0'))
for _, _, w in found:
    for l in range(29):
        for r in range(29):
            check(T[l] + w + T[r] * 2)
assert second
print(f'every one of {slips} slips has fifteen failed starts or a short break beside it; {second} need the second case')

# four_attained: the row and random finite tails beyond its first 579 sites.
row0 = 972642040210275136858283123289591812653362
base = None
for trial in range(4):
    row = [(row0 >> i) & 1 for i in range(579)] + [0 if not trial else rng.getrandbits(1) for _ in range(27 + 960 - 579)]
    out = []
    for t in range(961):
        if t % 4 == 0:
            out.append(row[0])
        w = [int(t % 4 > 0)] + row
        row = [w[i] ^ (w[i + 1] | w[i + 2]) for i in range(len(row) - 1)]
    assert base is None or out == base
    base = out
assert [i for i, v in enumerate(base) if v] == [128, 131]
assert [k for k in range(len(base) - 28) if base[k] != base[k + 28]] == [100, 103, 128, 131]
print('the four-slip row is black at samples 128 and 131 only, through sample 240, for four tails beyond site 579')

# Condrey's component A, recomputed as the vertices reachable from 825650 and back, contains every prefix of that row.
N = 1 << 20


def block(v):
    for c in (0, 1, 1, 1):
        v = (2 * v + c) ^ (v | (v >> 1))
    return v


succ = np.stack([block(np.arange(N, dtype=np.int64) | (z << 20)) % N for z in range(16)], 1)
back = np.zeros(N, bool)
back[825650] = True
while (grown := back | back[succ].any(1)).sum() > back.sum():
    back = grown
ahead, front = np.zeros(N, bool), np.array([825650])
while len(front):
    ahead[front] = True
    front = np.unique(succ[front])
    front = front[~ahead[front]]
A = ahead & back
assert A.sum() == 14179
x = row0
for k in range(201):
    assert A[x % N]
    x = block(x)
print('every one of its first 201 prefixes lies in A, recomputed here with 14179 vertices')
