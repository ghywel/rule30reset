"""claudeM5 (S57 research block, M334): what the clock extensions in white_run_of_pair really cost.

Lowry's reset with a p-clock: if diagonals j-1, j repeat from U and diagonal j is black at some s >= U, then
diagonals j, j+1 repeat from R+1, where R = U + ((s-U) mod p) is the black pulled back into [U, U+p).
For witnesses s, s' on consecutive diagonals the second extension therefore costs ((s'-s-1) mod p) + 1 ticks:
one tick when s' = s+1 (mod p), p ticks when s' = s (a horizontal row).

The proof's step 3 uses at most 4p+1 extensions and charges p to each. Witnesses on the slab at one tick s are
horizontal, so the 2p of them east of the join really cost p each. Witnesses in the alternating stretch are not:
site k+u flips at every tick from a to a + floor(u/2) + 1. This finds, for each p, the cheapest witness path
through the longest stretch (2p+1 sites) by dynamic programming, for both phases of the stretch.
Usage: python3 -I extension_cost.py > extension_cost.txt
"""
import math
import numpy as np


def stretch_cost(p, n, phase):
    """Least total cost of the n-1 extensions between consecutive witnesses at offsets 0..n-1."""
    best = None
    for u in range(n):
        top = u // 2 + 1
        taus = np.array([t for t in range(top + 1) if (u + t + phase) % 2 == 0])
        if best is None:
            best, prev = np.zeros(len(taus), dtype=np.int64), taus
            continue
        step = (taus[None, :] - prev[:, None] - 1) % p + 1  # rows: previous witness, columns: next witness
        best, prev = (best[:, None] + step).min(axis=0), taus
    return int(best.min())


print('p     sites  proof(p each)  a/a+1 only  cheapest  cheapest/(p log2 p)  wait 4p^2+3p+1 -> 2p^2+3p+1+cheapest')
for e in range(1, 10):
    p = 2 ** e
    n = 2 * p + 1
    cheapest = max(stretch_cost(p, n, ph) for ph in (0, 1))
    alt = sum(1 if (u % 2 == 1) else p - 1 for u in range(1, n))  # witnesses at a, a+1, a, ... (best phase)
    alt = min(alt, sum(p - 1 if (u % 2 == 1) else 1 for u in range(1, n)))
    old = 4 * p * p + 3 * p + 1
    new = 2 * p * p + 3 * p + 1 + cheapest
    print(f'{p:<5} {n:<6} {(n - 1) * p:<14} {alt:<11} {cheapest:<9} {cheapest / (p * math.log2(p)):<20.3f} '
          f'{old} -> {new} ({new / old:.3f})')
