"""Search for local copies over driven histories. Each bit lane is a separate evolution.
Negative results concern these finite observations, not eventual clocks on a finite seed.
"""
import json
from collections import Counter
from random import Random

SEED = 8761585422377072867
WIDTH = 128
ALL = (1 << WIDTH) - 1


def words(rng):
    for size in range(2, 12):
        for i in range(1, (1 << size)-1):
            w = format(i, f'0{size}b')
            if all(w < w[j:] + w[:j] for j in range(1, size)):
                yield w
    for _ in range(256):
        yield ''.join(rng.choice('01') for _ in range(rng.randrange(12, 40)))


def traces(w, rng, cut):
    # Each candidate t is in [16+p,16+2p). Retain the entire necessary cone.
    n = 2 * len(w) + 44
    y = [ALL * int(w[i % len(w)]) for i in range(n)]
    out = {0: y}
    if cut:
        # Deliberately break just the update at +1, still reconstruct the west.
        out[1] = [rng.getrandbits(WIDTH) for _ in range(n)]
    row = [rng.getrandbits(WIDTH) for _ in range(n+12)]
    for j in range(1+cut, 13):
        out[j] = []
    for t in range(n):
        for j in range(1+cut, 13):
            out[j].append(row[j-1-cut])
        row = [l ^ (c | r) for l, c, r in zip([out[cut][t]]+row, row, row[1:])]
    for i in range(0, -12, -1):
        out[i-1] = [f ^ (x | z) for f, x, z in zip(out[i][1:], out[i], out[i+1])]
    return out


def copies(w, out, small):
    best = 0
    winner = None
    lo, hi, lag = (-5, 2, 4) if small else (-12, 12, 12)
    for t in range(16+len(w), 16+2*len(w)):
        b = out[-1][t]
        if b in (0, ALL):
            continue
        result = {}
        for x in range(lo, hi+1):
            if x == 0:
                continue
            same = [(d, int(out[x][t+d] != b)) for d in range(-lag, lag+1)
                    if out[x][t+d] ^ b in (0, ALL)]
            if same:
                result[x] = same
        if len(result) > best:
            best = len(result)
            winner = [w, t, result]
    return best, winner


def main():
    rng = Random(SEED)
    sample = list(words(rng))
    data = {}
    for cut in [False, True]:
        hist = [Counter(), Counter()]
        first = [{}, {}]
        cases = []
        for w in sample:
            out = traces(w, rng, cut)
            counts = []
            for j in range(2):
                count, winner = copies(w, out, j == 0)
                hist[j][count] += 1
                first[j].setdefault(count, winner)
                counts.append(count)
            cases.append([w, *counts])
        data['cut' if cut else 'driven'] = dict(hist=hist, first=first, cases=cases)
    print(json.dumps(data, separators=(',', ':')))


if __name__ == '__main__':
    main()
