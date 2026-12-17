"""R236. For each western prefix, is the centre at its length fixed?
Enumerate all completions of the cone, including the starting centre.
Python 3.10+, assertions enabled. No third-party packages.
"""
import json
from families import bits, mask
from replay import evolve

assert __debug__


def classify(d):
    lanes = 1 << (d+1)
    full = mask(lanes)
    right = [full // ((1 << (1 << j))+1) << (1 << j) for j in range(d+1)]
    fixed = {}
    for w in range(1 << d):
        row = [full if (w >> j)&1 else 0 for j in reversed(range(d))] + right
        for _ in range(d):
            row = [a ^ (b | c) for a,b,c in zip(row,row[1:],row[2:])]
        value, = row
        if d <= 6:
            # Independent left-to-right scalar minterms on all 2d+1 input sites.
            for r in range(lanes):
                z = (w << (d+1)) | int(bits(r,d+1),2)
                for _ in range(d):
                    z = evolve(z)
                assert (z >> (2*d)) & 1 == (value >> r) & 1
        if value in (0,full):
            fixed[w] = int(value == full)
    if d:
        assert all(fixed[w ^ (1 << (d-1))] == 1-v for w,v in fixed.items())
    return fixed


def seed(fixed, n):
    h = len(fixed)-1
    row = 1
    west, trace = [], []
    for age in range(n+h):
        z = row >> age
        west.append((z >> 1) & mask(h))
        trace.append(z & 1)
        row = evolve(row)
    for d,f in enumerate(fixed):
        first = {}
        total = 0
        for t,w in enumerate(west[:n]):
            u = w & mask(d)
            if u in f:
                assert f[u] == trace[t+d]
                total += 1
                first.setdefault(bits(u,d), t)
        yield dict(visits=total,words=len(first),examples=list(first.items())[:4])


if __name__ == '__main__':
    H = 15
    fixed = [classify(d) for d in range(H+1)]
    stripe = int(('10'*H)[:H][::-1],2)
    summary = []
    for d,(f,s) in enumerate(zip(fixed,seed(fixed,65536))):
        ext = {k:sum(w & mask(k) == stripe & mask(k) for w in f) for k in range(8,d+1)}
        summary.append(dict(depth=d,forced=len(f),black=sum(f.values()),stripe_extensions=ext,
                            examples=[(bits(w,d),f[w]) for w in sorted(f)[:6]],seed=s))
    table = {}
    for b in range(8):
        w = (stripe & mask(9)) | (b << 9)
        table[bits(b,3)] = ''.join(str(fixed[d][w & mask(d)]) for d in (10,11,12))
    assert len(set(table.values())) == 8
    print(json.dumps(dict(cones=sum(2 << (2*d) for d in range(H+1)),
                          summary=summary, code=table),indent=2))
