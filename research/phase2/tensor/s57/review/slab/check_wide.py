"""claudeM5 (S57 research block, M334): the forward check of W(p) again, all starts at once, for larger p than check.py.
Written after the first run, as an extra check. Every start of the 2p free sites runs forward for bound + 4p ticks,
and the last tick with d_1 = ... = d_{2p+1} = 1 is recorded. PR 504 proves none occurs from its bound on.
usage: python3 check_wide.py PMIN PMAX"""
import sys
import numpy as np
for p in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    n, full = 2 * p, (1 << 2 * p) - 1
    bound = (2 * p // 3) * (2 * p + 1) + 4 * p + 1
    starts, W = np.arange(1 << n, dtype=np.uint32), -1
    for w in range(1 << n):
        x, y = w & ((1 << p) - 1), w >> p
        s = starts
        for t in range(bound + 4 * p):
            a, b = x >> t % p & 1, y >> t % p & 1
            if b and t > W and (s == full).any():
                W = t
            row = s << 2 | (b << 1 | a)
            s = np.unique((row ^ (row >> 1 | row >> 2)) & full)
    assert W < bound
    print(p, W, flush=True)
