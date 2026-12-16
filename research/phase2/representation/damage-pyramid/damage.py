"""Frozen run for M282: one flipped bit of Rule 30 read in base -2.

Rows are S45's frame bitsets: bit j is the cell at depth j from the right edge, and one tick is
F(a) = a xor ((a << 1) | (a << 2)), the right edge moving one site east.  For two rows a, b the
signed damage is D = X(b) - X(a), X the base -2 reading; K is the deepest differing depth (the
leftmost difference), c and u the common cells one and two sites west of it.

Run from anywhere: python3 damage.py   (standard library only, deterministic).
"""
import hashlib
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FRONTIER = os.path.join(HERE, '..', '..', 'wall4-front', 'frontier')
sys.path.insert(0, FRONTIER)
from check_itineraries import construct  # noqa: E402  (the frontier note's own construction)

WIDTH = 12000
EV = int('01' * (WIDTH // 2), 2)          # bits 0, 2, 4, ...
OD = EV << 1


def F(a):
    return a ^ ((a << 1) | (a << 2))


def val(a):
    assert a.bit_length() < WIDTH
    return (a & EV) - (a & OD)


def marks(a):                           # bit j: d_j black, d_{j-1} white, d_{j-2} black
    return a & ~(a << 1) & (a << 2)


def bit(a, i):
    return (a >> i) & 1 if i >= 0 else 0


def sgn(n):
    return (n > 0) - (n < 0)


def lg(n):
    n = abs(n)
    b = n.bit_length()
    return b - 53 + math.log2(n >> (b - 53)) if b > 53 else math.log2(n)


def classify(a, b):
    """Predicted case and sign factor for the next tick, from the current pair only."""
    K = (a ^ b).bit_length() - 1
    c, u = bit(a, K + 1), bit(a, K + 2)
    if c == 0:
        return ('advance-black', K + 2, -1) if u else ('advance-white', K + 2, +1)
    w, o = (a, b) if bit(a, K) == 0 else (b, a)
    if bit(w, K - 1) == 0:
        return 'hold', K + 1, +1
    if bit(o, K - 1) | bit(o, K - 2):
        return 'retreat-1', K, -1
    return 'retreat-long', None, None


class Tally:
    def __init__(self):
        self.ticks = self.changes = self.exceptions = self.sign_rule = self.tripling = 0
        self.case = {}
        self.case_changes = {}

    def add(self, other):
        for k in ('ticks', 'changes', 'exceptions', 'sign_rule', 'tripling'):
            setattr(self, k, getattr(self, k) + getattr(other, k))
        for d_self, d_other in ((self.case, other.case), (self.case_changes, other.case_changes)):
            for k, v in d_other.items():
                d_self[k] = d_self.get(k, 0) + v


def run(a, b, ticks, tally, logs=None):
    D = val(b) - val(a)
    for t in range(ticks):
        K = (a ^ b).bit_length() - 1
        e = bit(b, K) - bit(a, K)
        if sgn(D) != e * (-1) ** K:              # the sign is the deepest digit's
            tally.sign_rule += 1
        case, K_pred, factor = classify(a, b)
        dB = val(marks(b)) - val(marks(a))
        a, b = F(a), F(b)
        D_next = val(b) - val(a)
        if D_next != 3 * D - 2 * dB:
            tally.tripling += 1
        K_next = (a ^ b).bit_length() - 1
        changed = sgn(D_next) != sgn(D)
        tally.ticks += 1
        tally.changes += changed
        tally.case[case] = tally.case.get(case, 0) + 1
        tally.case_changes[case] = tally.case_changes.get(case, 0) + changed
        if case == 'retreat-long':
            if not K_next < K:
                tally.exceptions += 1
        elif K_next != K_pred or sgn(D_next) != factor * sgn(D):
            tally.exceptions += 1
        if logs is not None:
            logs.append(lg(D_next))
        D = D_next
    return tally


def report(name, T):
    print(f'{name}: {T.ticks} ticks, sign-law exceptions {T.exceptions}, deepest-digit sign '
          f'failures {T.sign_rule}, tripling-law failures {T.tripling}')
    print(f'  sign changes {T.changes} ({T.changes / T.ticks:.4f} of ticks)')
    for k in ('advance-white', 'advance-black', 'hold', 'retreat-1', 'retreat-long'):
        n, c = T.case.get(k, 0), T.case_changes.get(k, 0)
        print(f'  {k:14s} {n:7d} ticks ({n / T.ticks:.4f}), sign changed on {c}')


def main():
    for path in (os.path.abspath(__file__), os.path.join(FRONTIER, 'check_itineraries.py')):
        print(os.path.basename(path), hashlib.sha256(open(path, 'rb').read()).hexdigest())

    # 1, 4, 5: interior and edge flips on the single seed.
    seed = [1]
    while len(seed) < 2400:
        seed.append(F(seed[-1]))
    seed_tally, slopes, remainders = Tally(), [], []
    for t0 in (200, 400, 800):
        for k0 in (5, t0 // 2, t0, (3 * t0) // 2, 2 * t0 - 5):
            logs = []
            run(seed[t0], seed[t0] ^ (1 << k0), 1500, T := Tally(), logs)
            seed_tally.add(T)
            if t0 == 800 and k0 in (400, 800, 1200):
                slopes.append(((t0, k0), (logs[1499] - logs[499]) / 1000))
                remainders += [logs[t + 999] - 1000 * math.log2(3) - logs[t - 1] for t in range(1, 501, 50)]
    report('seed flips (15 runs)', seed_tally)

    # 3, 5: fair rows of 2001 bits, flip at depth 1000.
    rng = random.Random(30)
    fair_tally = Tally()
    for _ in range(20):
        a = rng.getrandbits(2000) | (1 << 2000)
        logs = []
        run(a, a ^ (1 << 1000), 1500, T := Tally(), logs)
        fair_tally.add(T)
        slopes.append(('fair', (logs[1499] - logs[499]) / 1000))
        remainders += [logs[t + 999] - 1000 * math.log2(3) - logs[t - 1] for t in range(1, 501, 50)]
    report('fair rows (20 runs)', fair_tally)
    big = fair_tally.case_changes.get('advance-black', 0) + fair_tally.case_changes.get('retreat-1', 0)
    print(f'  share of changes from black advances and one-site retreats: {big / fair_tally.changes:.4f}')
    nl = fair_tally.case.get('retreat-long', 0)
    print(f'  longer retreats reversing the sign: {fair_tally.case_changes.get("retreat-long", 0)} of {nl}'
          f' ({fair_tally.case_changes.get("retreat-long", 0) / max(nl, 1):.4f})')

    # 5: growth.
    print('slopes of log2|D| from tick 500 to 1500:', ', '.join(f'{s:.4f}' for _, s in slopes))
    print(f'  range [{min(s for _, s in slopes):.4f}, {max(s for _, s in slopes):.4f}]; largest forward-sum '
          f'remainder exponent at N=1000: {max(remainders):.1f} over {len(remainders)} starts')

    # 2: the frontier note's programmed fronts (same easts and words as check_itineraries.main).
    from itertools import product
    random30 = random.Random(30)
    easts = [set(), {2}, set(range(2, 23, 2)), {p for p in range(2, 23) if random30.randrange(2)}]
    pairs = constant = 0
    prog_tally = Tally()
    for east in easts:
        for n in range(8):
            for waits in product([1, 2], repeat=n):
                black = construct(east, waits)
                R0 = max(black | {0}) + 1
                a = sum(1 << (R0 - p) for p in black)
                b = a ^ (1 << R0)
                horizon = 1 + sum(waits)
                signs, x, y = [], a, b
                for _ in range(horizon + 1):
                    signs.append(sgn(val(y) - val(x)))
                    x, y = F(x), F(y)
                run(a, b, horizon, prog_tally)
                pairs += 1
                constant += len(set(signs)) == 1
    print(f'programmed fronts: {pairs} pairs, sign constant over every programmed tick in {constant}')
    report('programmed fronts', prog_tally)

    # 4: popcount identity and the R162 integer defect.
    rng = random.Random(31)
    rows = [rng.getrandbits(rng.randrange(1, 400)) for _ in range(2000)] + seed[:1500]
    pc = lambda z: bin(z).count('1')
    bad = sum(pc(F(z)) != 3 * pc(z) - 3 * pc(z & (z << 1)) - 2 * pc(marks(z)) for z in rows)
    print(f'popcount identity: {len(rows)} rows, failures {bad}')
    x, y1, y2, y12 = 0b10, 0b110, 0b011, 0b111
    bad = 0
    for s in range(1500):
        E = val(y12) - val(y1) - val(y2) + val(x)
        if E != val(seed[s + 1]) - 4 * val(seed[s]) + 3 - 2 * bit(seed[s + 1], 1):
            bad += 1
        x, y1, y2, y12 = F(x), F(y1), F(y2), F(y12)
    print(f'R162 integer defect: 1500 ages, failures {bad}')


if __name__ == '__main__':
    main()
