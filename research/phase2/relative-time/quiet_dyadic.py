"""Forced-wall mismatch counts for a single flip n sites east of the observer.

The K83.B stopped-wall identity weights a path with m gate mismatches by 2^-m.
The dyadic test asks how often fewer than ceil(2 log2(k+1)) appear by 6*2^k.
"""
from collections import Counter
from fractions import Fraction
import json
import random


def forced(east, coins, distance, ticks):
    a, b = east, east ^ (1 << (distance - 1))
    mask = (1 << ticks) - 1
    mismatches = 0
    first = ticks
    for t in range(ticks):
        trial = (a ^ b) & 1
        if trial:
            if mismatches == 0:
                first = t
            mismatches += 1
        drive = trial | (coins & 1)
        coins >>= 1
        a = (((a << 1) | drive) ^ (a | (a >> 1))) & mask
        b = (((b << 1) | drive) ^ (b | (b >> 1))) & mask
    return mismatches, first


def whole_line_silence(distance, ticks):
    count = 0
    for initial in range(1 << (2 * ticks + 1)):
        a, b = initial, initial ^ (1 << (ticks + distance))
        for _ in range(ticks):
            a = (a << 1) ^ (a | (a >> 1))
            b = (b << 1) ^ (b | (b >> 1))
            if ((a ^ b) >> ticks) & 1:
                break
        else:
            count += 1
    return Fraction(count, 1 << (2 * ticks + 1))


def verify():
    ticks = 5
    counts = {}
    for distance in (1, 2, 4):
        total = 0
        for east in range(1 << ticks):
            for coins in range(1 << ticks):
                mismatches, _ = forced(east, coins, distance, ticks)
                total += 1 << (ticks - mismatches)
        probability = Fraction(total, 1 << (3 * ticks))
        assert probability == whole_line_silence(distance, ticks)
        counts[distance] = str(probability)
    return counts


def main():
    samples = 2048
    seed = 202612044
    rng = random.Random(seed)
    result = {'seed': seed, 'pairs per distance': samples, 'five-tick control': verify(), 'scales': []}
    for k in range(4, 10):
        n = 1 << k
        ticks = 6 * n
        threshold = ((k + 1) ** 2 - 1).bit_length()
        counts = []
        misses = Counter()
        for _ in range(samples):
            m, first = forced(rng.getrandbits(ticks), rng.getrandbits(ticks), n, ticks)
            counts.append(m)
            if m < threshold:
                if m == 0:
                    misses['no mismatch'] += 1
                elif first >= 5 * n:
                    misses['first mismatch at or after 5n'] += 1
                else:
                    misses['first mismatch before 5n'] += 1
        counts.sort()
        result['scales'].append({'distance': n, 'deadline': ticks, 'threshold': threshold,
                                 'shortfall': sum(misses.values()), 'reasons': dict(misses),
                                 'minimum': counts[0], 'lower median': counts[(samples - 1) // 2]})
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
