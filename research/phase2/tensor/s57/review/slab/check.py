"""claudeM5 (S57 research block, M334): slab.cpp's W(p) by an independent forward method, for small p.
Run every pair of words and every start forward until the state at a fixed phase recurs; the last tick with
d_1 = ... = d_{2p+1} = 1 is W. A slab inside the final cycle would make W infinite, which PR 504 excludes.
usage: python3 -I check.py PMAX"""
import sys
for p in range(1, int(sys.argv[1]) + 1):
    n, full, W = 2 * p, (1 << 2 * p) - 1, -1
    for w in range(1 << 2 * p):
        x, y = w & ((1 << p) - 1), w >> p
        for start in range(1 << n):
            s, t, seen = start, 0, set()
            while True:
                if t % p == 0:
                    if s in seen: break
                    seen.add(s)
                a, b = x >> t % p & 1, y >> t % p & 1
                if b and s == full: W = max(W, t)
                row = s << 2 | b << 1 | a
                s = (row ^ (row >> 1 | row >> 2)) & full   # site j+2 from old sites j, j+1, j+2
                t += 1
            cycle = s
            for _ in range(p):                              # no slab may sit in the final cycle
                a, b = x >> t % p & 1, y >> t % p & 1
                assert not (b and s == full), (p, x, y)
                row = s << 2 | b << 1 | a; s = (row ^ (row >> 1 | row >> 2)) & full; t += 1
    print(p, W)
