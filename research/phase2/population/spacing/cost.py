"""Check the exact minimum swap cost for each attainable gain on balanced rows."""

from itertools import combinations
from math import comb


def row_from_gaps(t, gaps):
    d = 0
    b = [0]
    for g in gaps:
        low = (g-1)//2
        high = g-1-low
        for h in [-1]*low + [g-1] + [-1]*high:
            d += h
            b.append(2*len(b)+d)
    assert d == 0 and len(b) <= t+1
    return tuple(b + list(range(2*len(b), 2*t+1, 2)))


def optimal(t, gain):
    if gain >= 2:
        assert 2*(gain-2) <= t
        return gain-2, row_from_gaps(t, [2]*(gain-2))
    loss = 2-gain
    assert loss+3 <= t
    q = min((loss+3)//4, (t-loss)//3)
    a, r = divmod(loss+3*q, q)
    cost = (q-r)*(a*a//4) + r*((a+1)**2//4)
    return cost, row_from_gaps(t, [a]*(q-r) + [a+1]*r)


def measure(t, b):
    assert len(b) == t+1 and b[0] == 0 and b[-1] == 2*t
    assert all(v > u for u, v in zip(b, b[1:]))
    x = sum(1 << (i+2) for i in b)
    # Pad by two low white bits at the western edge for the first child triple.
    gain = sum((30 >> (((x >> i & 1) << 2) | (x >> (i+1) & 1) << 1 |
                        (x >> (i+2) & 1))) & 1 for i in range(2*t+3)) - t - 1
    moves = sum(abs(u-2*i) for i, u in enumerate(b))
    return gain, moves


def check(t):
    best = {}
    n = 0
    for interior in combinations(range(1, 2*t), t-1):
        b = (0,) + interior + (2*t,)
        gain, moves = measure(t, b)
        gaps = [v-u-1 for u,v in zip(b,b[1:])]
        assert gain == 2 + sum(3-g for g in gaps if g >= 2)
        assert moves >= sum(g*g//4 for g in gaps) >= max(gain-2, 3*(2-gain))
        best[gain] = min(moves, best.get(gain, moves))
        n += 1
    assert n == comb(2*t-1, t-1)
    assert sorted(best) == list(range(min(2, 5-t), 3+t//2))
    for gain, moves in best.items():
        cost, b = optimal(t, gain)
        assert cost == moves and measure(t, b) == (gain, moves)
    print(t, n, len(best))
    return n


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    print('t rows gains')
    print('Total checked', sum(check(t) for t in range(1,13)))
