"""Exact extrema of moving-checkerboard mismatches on five successive rows.

The initial word has length 2t+1, begins 11, ends 1 and has zero exterior.
No assumption that the row comes from a seed. For t=0 check the seed itself.
Run with python3 -I five_rows.py. No external packages or network.
"""
from itertools import product

if not __debug__:
    raise SystemExit('Enable assertions')


def mismatch(bits, j, first):
    # Most recent bit is bit zero. Row r+1 at index j (counting
    # from its own left edge) uses bits j-2, j-1, j of row r.
    n = 0
    for r in range(5):
        if r >= first:
            n += (bits & 1) == (j % 2)
        bits = (bits >> 2) ^ ((bits >> 1) | bits)
    return n


# State v stores the last eight input bits. This is sufficient, because
# the fifth reading at j depends on the original bits j-8 through j.
# Process pairs to keep each first letter at an even index.
def pair(v, a):
    w = 4*v + a
    return w % 256, mismatch(w >> 1, 0, 0) + mismatch(w, 1, 0)


# The final black is at j=2t. Feed eight white exterior cells to finish
# the other four rows. At j=2t+d count only rows r with 2r >= d.
def tail(v):
    return sum(mismatch((2*v+1) << d, d, (d+1)//2) for d in range(9))


edges = [[pair(v, a) for a in range(4)] for v in range(256)]


def extend(old, fn):
    return [fn(cost + old[dest] for dest, cost in moves) for moves in edges]


def extrema(fn, step):
    # V_k is the optimal cost when k free pairs precede the final 1.
    # The initial 11 is fixed. Its cost is counted separately.
    initial, initial_cost = pair(0, 3)
    V = [tail(v) for v in range(256)]
    costs = []
    for k in range(8):
        costs.append(initial_cost + V[initial])
        V = extend(V, fn)
    # V_8 = V_7 + step on every state. The update commutes with
    # translating all entries by a constant. This proves the same
    # increment on every subsequent step, without iteration.
    W = [tail(v) for v in range(256)]
    for _ in range(7):
        W = extend(W, fn)
    assert V == [w+step for w in W]
    return costs


def direct(word):
    # Independent ordinary-coordinate evolution via the decimal rule table.
    total = 0
    for _ in range(5):
        total += sum(x != (1-j%2) for j,x in enumerate(word))
        p = (0, 0) + word + (0, 0)
        word = tuple((30 >> (4*x + 2*y + z)) & 1 for x, y, z in zip(p, p[1:], p[2:]))
    return total


def main():
    lo, hi = extrema(min, 4), extrema(max, 6)
    print('t                 ', list(range(1,9)))
    print('minimum           ', lo)
    print('maximum           ', hi)
    assert all(l >= 4*t+11 and h <= 6*t+11 for t,(l,h) in enumerate(zip(lo,hi),1))
    assert lo[-1] == 4*8+11 and hi[-1] == 6*8+11
    print('All 256 states certify slope +4 and +6 from t = 8.')
    assert direct((1,)) == 10
    print('Seed at t = 0: 10 mismatches out of 25.')
    n = 0
    for t in range(1,9):
        all_costs = [direct((1,1)+xs+(1,)) for xs in product((0,1),repeat=2*t-2)]
        assert min(all_costs) == lo[t-1] and max(all_costs) == hi[t-1]
        n += len(all_costs)
    print(n,'initial words, independent truth-table extrema all agree.')


if __name__ == '__main__':
    main()
