"""Check S50's edge and short-prefix examples with ordinary finite initial rows."""
from itertools import product


def step(row):
    return [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]


def simulate(row, time):
    for _ in range(time):
        row = step(row)
    return row


def bits(values):
    return ''.join(map(str, values))


def history(k, suffix, east):
    """Set the west one bit at a time, then recompute by forward evolution.

    Bit 0 of east is site +1. Extending at the left flips the new centre
    output with the new bit, since Rule 30 is left permutive. The far east
    and west are zero. No belief about the moving boundary enters here.
    """
    trace = [1] * k + list(suffix)
    n = len(trace) - 1
    assert east < 2**n
    row = [trace[0]] + [(east >> i) & 1 for i in range(n)]
    for t in range(1, n + 1):
        row.insert(0, 0)
        row[0] = simulate(row[:2*t+1], t)[0] ^ trace[t]
    rows = [row]
    for _ in range(n):
        rows.append(step(rows[-1]))
    assert [r[len(r)//2] for r in rows] == trace
    return rows


def patch(rows, at, j):
    r = rows[at]
    c = len(r)//2
    assert c >= j
    return bits(r[c-j:c+j+1])


def check():
    ys = [history(9, [0]*7, e) for e in (0, 4)]
    assert len({patch(y, 11, 2) for y in ys}) == 1
    assert [patch(y, 12, 3)[-1] for y in ys] == ['1', '0']
    for y in ys:
        print('initial -15..15', bits(y[0]), 'tick 11', patch(y, 11, 2),
              'tick 12', patch(y, 12, 3))
    assert patch(history(9, [0, 1, 1, 0, 1], 0), 11, 2) == '11100'
    vals = [int(patch(history(9, [0,a,b,0,0], 0), 11, 2)[1])
            for a, b in product(range(2), repeat=2)]
    assert sum(vals) % 2 == 1
    print('site -1 for 0ab00 in order 00,01,10,11', bits(vals))
    # Failure for K excludes all smaller K by moving the starting tick.
    for j, k, east in ((1, 7, 19), (2, 7, 19), (3, 15, 69), (4, 15, 69)):
        pair = [patch(history(k, [0]*(2*j+1), e), k+j, j) for e in (0, east)]
        assert pair[0] != pair[1]
        print('j', j, 'K', k, 'east 0 and', east, *pair)


if __name__ == '__main__':
    check()
