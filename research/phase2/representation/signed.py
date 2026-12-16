"""R193. Exact checks from ordinary cells and a moving reader of the singleton."""
from collections import Counter
from functools import cache


def tick(bits):
    """Right edge first, with gates evaluated on the individual cells."""
    padded = [0, 0, *bits, 0, 0]
    return [a ^ (b | c) for c, b, a in zip(padded, padded[1:], padded[2:])]


def signed(bits):
    x = 0
    for bit in reversed(bits):
        x = bit - 2*x
    return x


def marks(bits):
    return [0, 0] + [a & (1-b) & c for c, b, a in zip(bits, bits[1:], bits[2:])]


def digit(x, j):
    """Convert a signed integer to digits of base -2, least significant first."""
    for _ in range(j):
        x = (x - (x & 1)) // -2
    return x & 1


def valuation(x):
    assert x
    return (x & -x).bit_length()-1


def signed_checks():
    count = 0
    for w in range(13):
        for u in range(1 << w):
            a = [(u >> j) & 1 for j in range(w)]
            assert signed(tick(a)) == 3*signed(a) - 2*signed(marks(a))
            count += 1
    print(count, "finite words")
    a = [1]
    rows, defects, centers = [], [], []
    for t in range(513):
        rows.append(signed(a))
        defects.append(signed(marks(a)))
        centers.append(a[t])
        a = tick(a)
    for n in range(513):
        total = 3**n - 2*sum(3**(n-1-t)*defects[t] for t in range(n))
        assert total == rows[n] and digit(total, n) == centers[n]
    print("513 centre bits", "".join(map(str, centers[:32])))
    powers = {h: 3**h for h in range(8, 257, 8)}
    for t in range(256):
        for h, p in powers.items():
            assert valuation(rows[t+h] - p*rows[t]) == valuation(h)+2
    print(256*len(powers), "jumps")
    for t in range(8):
        print("tick", t, "X", rows[t], "101 mask", defects[t], "next X", rows[t+1])


def packed(row):
    return row ^ ((row << 1) | (row << 2))


@cache
def depth(j):
    row = 1
    for _ in range(1 << j):
        row = packed(row)
    return valuation(row-1)


def moving_cell(t):
    """Return (depth, colour) in the unmodified pyramid. T_m = 2^(4^m)."""
    if t < 16:
        return 0, 1
    m = 1
    while 4**(2*m) <= t.bit_length()-1:
        m *= 2
    j = m + (t % m)
    d = depth(j)
    row = 1
    for _ in range(t % (2 << j)):
        row = packed(row)
    return d, (row >> d) & 1


def schedule_checks():
    for m in (1, 2, 4, 8):
        length = 4**m
        start = 1 << length
        # T_m is a multiple of the schedule period. Simulate the cycle once.
        ds = [depth(j) for j in range(m, 2*m)]
        mask = (1 << (max(ds)+1))-1
        row = 1
        word = []
        for t in range(length):
            d = ds[t % m]
            word.append((row >> d) & 1)
            if t < 2*m or t == length-1:
                assert (d, word[-1]) == moving_cell(start+t)
            row = packed(row) & mask
        assert row == 1
        cycle = word + word[:m-1]
        counts = Counter(tuple(cycle[i:i+m]) for i in range(length))
        assert len(counts) == 2**m and set(counts.values()) == {2**m}
        print("m", m, "depths", *ds, "period", length, "each m-word", 2**m)


if __name__ == "__main__":
    signed_checks()
    schedule_checks()
