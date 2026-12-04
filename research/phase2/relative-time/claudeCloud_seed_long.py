#!/usr/bin/env python3
"""claudeCloud_seed_long.py: the single black cell's settled-wheel line at a longer horizon.

Added after the registration of K123, because run D's speed prediction failed and 6,119 sites could not say
whether the line is faster than the fair-row front. Same definitions as `seed` in claudeCloud_relative_time.py,
with a final period of 64 instead of 16 (valid for wheels below 87,866: kit Rule30LeftReset with the white wheels
of Rule30SeedLeftSide), without keeping the rows, and with the speed given in ten blocks so that its scatter
can be read.

  python3 claudeCloud_seed_long.py TICKS
"""
import json
import sys
from collections import Counter


def step(x):
    return (x << 1) ^ (x | (x >> 1))


def main(ticks, period=64):
    wheels = ticks // 2
    mask = (1 << wheels) - 1
    V = []
    row = 1 << ticks
    for t in range(ticks + 1):
        V.append((row >> (ticks - t)) & mask)
        row = step(row)
    onset = [0] * wheels
    seen = 0
    for t in range(ticks - period, -1, -1):
        new = (V[t] ^ V[t + period]) & ~seen
        seen |= new
        while new:
            b = new & -new
            onset[b.bit_length() - 1] = t + 1
            new ^= b
    del V
    use = int(0.6 * ticks)
    E = []
    j = 0
    for t in range(use):
        while j < wheels and onset[j] <= t:
            j += 1
        E.append(j)
    assert E[-1] < 87866 and E[-1] < wheels
    C = {0: 0}
    rec = 0
    for t in range(use):
        f = -t + E[t]
        while f < rec:
            rec -= 1
            C[-rec] = t
    k = -rec
    out = {'ticks': ticks, 'final period used': period, 'front read to tick': use, 'sites reached': k,
           'lowest unsettled wheel at the last tick read': E[-1],
           'latest onset among the wheels below it': max(onset[:E[-1]]),
           'front site over tick': {str(t): round((t - E[t]) / t, 4)
                                    for t in (10000, 20000, 40000, 60000, 80000) if t < use}}
    half = k // 2
    out['speed over the second half of the sites reached'] = round((k - half) / (C[k] - C[half]), 5)
    blocks = []
    for i in range(10):
        a = half + (k - half) * i // 10
        b = half + (k - half) * (i + 1) // 10
        blocks.append((b - a) / (C[b] - C[a]))
    mean = sum(blocks) / 10
    sd = (sum((v - mean) ** 2 for v in blocks) / 9) ** 0.5
    out['speed in ten blocks of the second half'] = [round(v, 4) for v in blocks]
    out['mean of the ten blocks'] = round(mean, 5)
    out['standard error from the ten blocks'] = round(sd / 10 ** 0.5, 5)
    waits = Counter(C[i + 1] - C[i] - 1 for i in range(1, k))
    tot = sum(waits.values())
    out['wait distribution (extra ticks: share)'] = {str(w): round(waits[w] / tot, 5) for w in range(0, 9)}
    out['mean wait'] = round(sum(w * v for w, v in waits.items()) / tot, 4)
    out['longest wait'] = max(waits)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main(int(sys.argv[1]))
