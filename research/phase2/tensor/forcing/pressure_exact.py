"""Exact reverse cancellation search for two Rule 30 histories. Python 3.9+.

Bit 0 is the nearest eastern site. A state records *both* full prefixes,
so the search below proves attainability as well as extinction bounds.
"""
from itertools import product


def children(parent, length, c):
    """Update on the driven right half, truncated at the specified width."""
    return (((parent << 1) | c) ^ (parent | (parent >> 1))) & ((1 << length) - 1)


def parents(child, m, c):
    """All words at +1 through +(m+1) producing this m-cell child under c."""
    for pair in range(4):
        x = pair
        for j in reversed(range(m)):
            x = 2*x + ((child >> j & 1) ^ bool(x & 3))
        if x & 1 == c:
            yield x >> 1


def check_reverse():
    for m in range(1, 9):
        for c, z in product(range(2), range(1 << m)):
            assert set(parents(z, m, c)) == {
                x for x in range(1 << (m+1)) if children(x, m, c) == z}


def distance(x, y):
    a = x ^ y
    assert a
    return (a & -a).bit_length()


def replay(word, n, d, pair):
    """Recover two finite whole rows from an extremal pair and replay Rule 30."""
    C = [int(word[(i-n) % len(word)]) for i in range(n+2)]
    starts = []
    for east in pair:
        e = east
        right = []
        for i in range(n+1):
            right.append(e & 1)
            e = children(e, n-i, C[i])
        mid = C
        row = C[0] | east << 1
        for k in range(n+1):
            left = [mid[t+1] ^ (mid[t] | right[t]) for t in range(n+1-k)]
            row = (row << 1) | left[0]
            right, mid = mid, left
        starts.append(row)
        for t in range(n+2):
            assert row >> (n+1) & 1 == C[t]
            row = (row << 1) ^ (row | row >> 1)
    # The low n+1 bits are the western half, with farthest site at bit 0.
    assert (starts[0] ^ starts[1]) % (1 << (n+1)) == 1
    assert distance(*pair) == n+1-d
    return starts


def exact(word, D, limit=200):
    """word[0]=0 is the phase when +1 differs and the centre is white."""
    assert word[0] == '0'
    states = [(0, 1)]
    last = [(0, None)] * (D+1)
    for i in range(1, limit + 1):
        c = int(word[-i % len(word)])
        nxt = []
        for u, v in states:
            left = list(parents(u, i, c))
            if not left:
                continue
            right = list(parents(v, i, c))
            for x, y in product(left, right):
                # At all earlier white times +1 must still agree.
                if not c and (x ^ y) & 1:
                    continue
                d = i+1-distance(x, y)
                if d <= D:
                    nxt.append((x, y))
                    last[d] = (i, (x, y))
        if not nxt:
            for d, (n, pair) in enumerate(last):
                if pair is not None:
                    replay(word, n, d, pair)
            return [n for n, _ in last]
        states = nxt
    raise AssertionError(f'No extinction certified for {word} through {limit} steps')


def primitive_contacts(p):
    for i in range(1, 1 << (p-1)):
        w = format(i, f'0{p}b')
        if w not in (w+w)[1:-1]:
            yield w


def bounds():
    print('period / primitive white phases / maximum reverse depth at exact cost')
    expected = {2:[28,28,28,28,44], 3:[11,11,21,21,36], 4:[18,18,28,28,29],
                5:[26,26], 6:[23,23], 7:[35,35], 8:[49,49], 9:[44,44],
                10:[47,47], 11:[46,46], 12:[55,55]}
    for p, target in expected.items():
        data = [exact(w, len(target)-1) for w in primitive_contacts(p)]
        actual = list(map(max, zip(*data)))
        assert actual == target, (p, actual)
        print(p, len(data), actual, flush=True)


def torus():
    # Rule30PrizeKit Rule30PeriodicBirthCounterexample.lean, def profiles.
    a = [42,44,52,6,51,29,20,7,53,25,1,57,12,55,21,25,41,12,
         39,58,40,14,43,50,2,51,24,47,42,50,19,24,15,53,17,28,
         23,37,4,39,48,31,21,37,38,48,30,43,34,56,46,11,8,15,
         33,62,42,11,13,33,60,23,5,49,29,22,16,30,3,61,21,22,
         26,3,57,46,10,35,58,44,32,60,6,59]
    def x(t,j):
        return a[j%84] >> (t%6) & 1
    for t, j in product(range(6), range(84)):
        assert x(t+1,j) == x(t,j-1) ^ (x(t,j) | x(t,j+1))
        assert x(t,0) == t%2
    g,h = ([next(j for j in range(1,85) if x(t,s*j) != x(t+2,s*j))
            for t in range(6)] for s in (-1,1))
    assert g == [1,2,1,4,3,2] and h == [1,1,1,2,2,1]
    print('Torus g,h,g-h',g,h,[u-v for u,v in zip(g,h)])


if __name__ == '__main__':
    check_reverse()
    torus()
    bounds()
