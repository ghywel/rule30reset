"""Check the gate count directly by evolving the light cones, without the Lean recurrence."""
from itertools import product

def ray(row, w):
    hits = [row[0]]
    for _ in range(w - 1):
        row = tuple(a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:]))
        hits.append(row[0])
    return hits

for w in range(1, 10):
    rays = [ray(r, w) for r in product([0, 1], repeat=2*w-1)]
    for k in range(w):
        mask = 1 << (2*w-2-2*k)
        opened = 0
        for j, v in enumerate(rays):
            other = rays[j ^ mask]
            assert v[:k] == other[:k]
            opened += (v[k] != other[k])
        assert opened * (1 << k) == len(rays), (w, k, opened)
print("Every row, widths 1–9 · toggling input 2k preserves earlier hits and changes hit k on exactly 2^-k of rows.")
