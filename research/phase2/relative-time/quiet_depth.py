"""Ordinary-time occupation of a one-flip western record on two-sided fair rows.

The output includes unfinished quiet spells at every observation horizon.
Only the initial fair bits in a finite physical cone are needed.
"""
from collections import Counter
from itertools import product
import json
import random


HORIZONS = (512, 2048, 4096, 8192)
DEPTHS = (1, 2, 4, 8, 16)
QUIET_LENGTH = 32
PAIRS = 256
SEED = 202612042


def evolve(row, mask):
    return ((row << 1) ^ (row | (row >> 1))) & mask


def bit(row, site):
    return (row >> site) & 1


def check_cones():
    """Check the delayed, one-cell charge over all local predecessor rows."""
    tests = successes = 0
    for west in range(4):
        # Bit 3 is the old record, bits 2 and 1 its two common western cells.
        shared = west << 1
        for first, second in product(range(16), repeat=2):
            a, b = shared | (first << 3), shared | (second << 3)
            x, y = evolve(a, 255), evolve(b, 255)
            difference = x ^ y
            candidate = not bit(difference, 3) and bit(difference, 4)
            if candidate and not bit(x, 3):
                assert not bit(difference, 2)
                assert bit(evolve(x, 255) ^ evolve(y, 255), 3)
                successes += 1
            tests += 1
    return {'predecessor pairs': tests, 'successful white trials': successes}


def observe(rng, ticks, horizons):
    origin = 2 * ticks + 4
    width = 2 * origin + 1
    mask = (1 << width) - 1
    a = rng.getrandbits(width)
    b = a ^ (1 << origin)
    difference = a ^ b
    record = origin
    quiet_age = 0
    largest_gap = 0
    largest_quiet = 0
    due = None
    counts = Counter()
    gaps = Counter()
    late_gaps = Counter()
    snapshots = {}

    for t in range(ticks):
        left = (difference & -difference).bit_length() - 1
        gap = left - record
        assert gap >= 0
        gaps[gap] += 1
        largest_gap = max(largest_gap, gap)
        quiet_age = quiet_age + 1 if gap else 0
        largest_quiet = max(largest_quiet, quiet_age)
        if quiet_age == QUIET_LENGTH:
            counts['in long spells'] += QUIET_LENGTH
        elif quiet_age > QUIET_LENGTH:
            counts['in long spells'] += 1
            late_gaps[gap] += 1

        x, y = evolve(a, mask), evolve(b, mask)
        next_difference = x ^ y
        if due is not None:
            assert due == record and bit(next_difference, due)
        gain = bit(next_difference, record - 1)
        assert gain == (gap == 0 and not bit(a, record - 1))
        candidate = not bit(next_difference, record) and bit(next_difference, record + 1)
        white = candidate and not bit(x, record)
        due = record if white else None
        if white:
            assert not gain
        counts['candidates'] += int(candidate)
        counts['white trials'] += int(white)
        counts['gains'] += gain
        record -= gain
        a, b, difference = x, y, next_difference

        if t + 1 in horizons:
            snapshot = counts.copy()
            snapshot['ticks'] = t + 1
            snapshot['active'] = gaps[0]
            snapshot['quiet'] = t + 1 - gaps[0]
            snapshot['excess after 32'] = sum(late_gaps.values())
            for depth in DEPTHS:
                snapshot[f'gap > {depth}'] = sum(n for k, n in gaps.items() if k > depth)
                snapshot[f'late gap > {depth}'] = sum(n for k, n in late_gaps.items() if k > depth)
            snapshots[t + 1] = (snapshot, largest_gap, largest_quiet)
    return snapshots


def main():
    rng = random.Random(SEED)
    totals = {h: Counter() for h in HORIZONS}
    maxima = {h: [0, 0] for h in HORIZONS}
    for _ in range(PAIRS):
        for h, (counts, gap, quiet) in observe(rng, HORIZONS[-1], HORIZONS).items():
            totals[h].update(counts)
            maxima[h][0] = max(maxima[h][0], gap)
            maxima[h][1] = max(maxima[h][1], quiet)
    print(json.dumps({'pairs': PAIRS, 'seed': SEED, 'local check': check_cones(),
                      'totals': totals, 'maximum [gap, consecutive quiet]': maxima}, indent=2))


if __name__ == '__main__':
    main()
