"""Shortest finite centre prescription whose minimum attainable delay is odd.
The terminal white gate is included. Python 3.9+, no dependencies.
"""
from collections import Counter
from itertools import combinations, product


def trace(e, centre):
    observations = []
    for c in centre:
        observations.append(c | (e & 1))
        e = (2*e | c) ^ (e | (e >> 1))
    return observations


def catalogue(centre):
    n = len(centre) - 1
    traces = [trace(e, centre) for e in range(1 << (n+1))]
    out = Counter()
    for x, y in combinations(range(len(traces)), 2):
        u, v = traces[x], traces[y]
        if u[:-1] == v[:-1] and u[-1] != v[-1]:
            h = ((x^y) & -(x^y)).bit_length()
            out[n+1-h] += 1
    return out


def check():
    for n in range(7):
        counts = Counter()
        for bits in product((0, 1), repeat=n):
            centre = bits + (0,)
            hist = catalogue(centre)
            d = min(hist, default=-1)
            counts[d] += 1
            if d > 0 and d % 2:
                print('Odd minimum', n, ''.join(map(str, centre)), dict(sorted(hist.items())))
                assert n == 6
        print('n, histogram of minima (-1 = no pair)', n, dict(sorted(counts.items())))
    word = tuple(map(int, '1111010'))
    assert min(catalogue(word)) == 3
    rows = ['111001010000000', '011001010001000']
    x, y = [[int(c) for c in row] for row in rows]
    assert [i-7 for i in range(15) if x[i] != y[i]] == [-7, 4]
    for t, c in enumerate(word + (1,)):
        m = len(x)//2
        assert x[m] == y[m] == c
        if t == 6:
            assert x[m-1] != y[m-1] and x[m+1] != y[m+1]
        print(t, ''.join(map(str, x)), ''.join(map(str, y)))
        x, y = ([a ^ (b | c) for a,b,c in zip(z,z[1:],z[2:])] for z in (x,y))


if __name__ == '__main__':
    check()
