"""R424. Verify both 24-site bounds with exact integers."""
import hashlib
import sys
from pathlib import Path

graph = Path(sys.argv[1]).read_bytes()
expected = {
    'c74e5433d86f6c1d616c7d8c18241c12fae840aedaebf9d2f83df80d1796e37d': (5425, 1225, 431, 543, 650),
    'a1faa1afddfa11d1afd1102edca5ed169b35b4ce41a3a0b3ba9933f0fcb9f7a8': (19305, 1250, 2141, 589, 675),
}[hashlib.sha256(graph).hexdigest()]
edges = [tuple(map(int, row.split())) for row in graph.splitlines()]
p, q = 1371, 1250
assert p**15 < 4*q**15 and p**30 < 16*q**30
assert 1097**15 > 4*1000**15 and 1097**30 > 16*1000**30
assert len(edges) == expected[0]
assert all(len(row) == 2 and all(-1 <= j < len(edges) for j in row) for row in edges)

def step(x):
    y = x + [0]
    return [y[i] + y[j] for i, j in edges]

v = [1] * len(edges)
for k in range(4001):
    w = step(v)
    if k % 25 == 0 and all(a*q <= b*p for a, b in zip(w, v)):
        print('upper weight (I+A)^k 1, k =', k)
        break
    v = [a+b for a, b in zip(v, w)]
else:
    raise ValueError('no upper weight')
u = [1] * len(edges)
P = Q = 1
peak = arg = 0
for m in range(2501):
    c = (u[0]*Q + P - 1)//P
    if c > peak:
        peak = c
        arg = m
    if m % 25 == 0 and all(a*(v[0]*Q) <= b*(peak*P) for a,b in zip(u,v)):
        print('integer constant', peak, 'first forced at', arg, 'domination at', m)
        break
    u = step(u)
    P *= p
    Q *= q
else:
    raise ValueError('no domination')
assert (k, peak, arg, m) == expected[1:]
print('15 and 30 verified')
