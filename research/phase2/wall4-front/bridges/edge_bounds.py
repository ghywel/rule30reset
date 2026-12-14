"""Integer overlap bounds and exact fair-input merge times for edge.py."""
from fractions import Fraction as F
from edge import graph, diagonal


def overlaps(n):
    words, _ = graph(n, diagonal)
    vertices = {v: i for i, v in enumerate(sorted({w[:-1] for w in words}))}
    out = [[] for _ in vertices]
    for w in words:
        out[vertices[w[:-1]]].append(vertices[w[1:]])
    assert all(out)
    x = [1]*len(out)
    best = F(4)
    for r in range(129):
        y = [sum(x[j] for j in adj) for adj in out]
        # Test each candidate without floating point eigenvalue estimates.
        if r in (4, 8, 16, 32, 64, 128):
            a = max(F(b, c) for b, c in zip(y, x))
            if a < best:
                best, chosen = a, r
                witness = x, y
        x = y
    bound = F(-(-1000*best.numerator // best.denominator), 1000)
    assert all(bound.numerator*a >= bound.denominator*b
               for a, b in zip(*witness))
    print('overlaps', n, chosen, best, 'rounded up', bound, flush=True)


def transient(k):
    """Reachable nonsingleton images of all diagonal states."""
    _, edges = graph(k, diagonal)
    sets = [frozenset(range(len(edges)))]
    index = {sets[0]: 0}
    moves = []
    for s in sets:
        nxt = []
        for y in (0, 1):
            t = frozenset(edges[i][y] for i in s)
            if len(t) == 1:
                nxt.append(None)
                continue
            if t not in index:
                index[t] = len(sets)
                sets.append(t)
            nxt.append(index[t])
        moves.append(nxt)
    return moves


def solve(moves, z=None):
    """Mean hitting time if z is absent, E[z^T] otherwise."""
    mean = z is None
    rows = []
    for i, pair in enumerate(moves):
        row = {i: F(2), None: F(2) if mean else F(0)}
        for j in pair:
            if j is None:
                if not mean:
                    row[None] += z
            else:
                row[j] = row.get(j, 0) - (1 if mean else z)
        for j in range(i):
            if mult := row.pop(j, 0):
                for h, v in rows[j].items():
                    row[h] = row.get(h, 0) - mult*v
        pivot = row.pop(i)
        assert pivot > 0
        rows.append({j: v/pivot for j, v in row.items() if v})
    ans = {None: 0 if mean else 1}
    for i in reversed(range(len(moves))):
        rhs = rows[i].get(None, 0)
        ans[i] = rhs - sum(v*ans[j] for j, v in rows[i].items() if j is not None)
    for i, (a, b) in enumerate(moves):
        assert ans[i] >= 1
        assert 2*ans[i] == ((2 + ans[a] + ans[b]) if mean else z*(ans[a] + ans[b]))
    return ans[0]


def fair(k):
    moves = transient(k)
    mean = solve(moves)
    z = F(101, 100)
    m = solve(moves, z)
    length = 0
    while z**(length*k) < m**10:
        length += 1
    print('fair', k, len(moves), mean, float(mean/k), 'per layer,',
          'moment at 1.01', m, 'threshold', F(length, 10), flush=True)


if __name__ == '__main__':
    for width in (6, 8, 10, 12, 14, 16):
        overlaps(width)
    for layers in (1, 2, 3):
        fair(layers)
