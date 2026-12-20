"""Replay the finite false-pass witnesses with scalar Rule 30. No packages needed."""
import argparse
from pathlib import Path


def rule(l, c, r):
    return l ^ (c | r)


def seq(word, n):
    return [int(word[j % len(word)]) for j in range(n)]


def passes(row, a):
    l, w, c, e = row
    return (w if not e else l ^ a[2]) == (a[0] ^ a[1])


def east_cell(x):
    # Phase at which the centre and east read 011 and 110.
    return int('000011111001'[-x % 12])


def evolve(row):
    return [rule(*triple) for triple in zip(row, row[1:], row[2:])]


def cone(centre, east):
    # Reconstruct the initial west, keeping the initial east fixed.
    n = len(centre) - 1
    r = [east(x) for x in range(1, n+1)]
    e = []
    for c in centre[:-1]:
        e.append(r[0])
        r = evolve([c] + r)
    c = centre[:]
    west = []
    while len(c) > 1:
        w = [child ^ (mid | right) for child, mid, right in zip(c[1:], c, e)]
        west.append(w[0])
        e, c = c, w
    return west[::-1] + [centre[0]] + [east(x) for x in range(1, n+1)]


def check(centre, east, a, n):
    # Test the actual exterior channel on the independently evolved finite row.
    assert len(centre) == len(a) == n+2 and a[0] != centre[0]
    initial = cone(centre, east)
    row = initial
    for i in range(n+2):
        m = len(row)//2
        assert row[m] == centre[i]
        if i < n:
            assert passes(row[m-2:m+2], a[i:i+3]), (i, a)
        row = evolve(row)
    return ''.join(map(str, initial))


def orbit_witnesses():
    # Exact additive constant at p = 2, with a finite starting row.
    a = seq('10', 8)
    d = [1, 1] + seq('101', 6)
    row = check([c ^ b for c, b in zip(a, d)], lambda x: 0, a, 6)
    print('p=2, six false passes, initial sites -7 through 7:', row)
    # Verify the ether formula modulo the spatial period.
    for x in range(12):
        assert rule(east_cell(x-1), east_cell(x), east_cell(x+1)) == east_cell(x+4)
    for k in range(1, 33):
        q, p = 3*k, 3*k+2
        word = '110'*k + '10'
        assert (word*2).find(word, 1) == p and '111' not in word*2
        n = 2*p
        a = seq(word, n+2)
        d = seq('101', n+2-q)
        centre = seq('011', q) + [x ^ y for x, y in zip(d, a[q:])]
        assert centre[q:q+p+1] == [0]*(p+1)
        check(centre, east_cell, a, n)
    print('2p false passes for k = 1 through 32, p = 3k+2')


def seed_checks(path):
    # Input columns are centre, west, east. Recover -2 exactly by the W update.
    with path.open('rb') as f:
        for s, word in [(1047145, '01'), (370441, '01011')]:
            n = 2*len(word)+2
            f.seek(4*s)
            sample = [tuple(map(int, f.readline().strip().decode())) for _ in range(n+2)]
            a = [int(word[(s+i) % len(word)]) for i in range(n+3)]
            assert sample[0][0] != a[0]
            for i in range(n+1):
                c, w, e = sample[i]
                c1, w1, _ = sample[i+1]
                assert rule(w, c, e) == c1
                left = w1 ^ (w | c)
                assert passes((left, w, c, e), a[i:i+3]) == (i < n)
            print('seed', s, word, 'passes', n, 'then fails')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cols', type=Path, help='optional seed CWE file, LF after each triple')
    args = ap.parse_args()
    orbit_witnesses()
    if args.cols:
        seed_checks(args.cols)
