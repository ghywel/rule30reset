"""Finite examples for the conditional period-two links. West is the low bit."""
from collections import Counter
from itertools import product


def seed(n):
    r = 1
    for t in range(n):
        yield (r << 12) >> t & ((1 << 25)-1)
        r = (r << 2) ^ ((r << 1) | r)


def bit(row, x):
    return (row >> (12+x)) & 1


def run5or6(row):
    return int(not any(bit(row, j) for j in range(1, 6)) and
               any(bit(row, j) for j in (6, 7)))


def trials():
    # White centre, eight western and eight eastern cells. Compare all
    # physical cones with no masking and a direct, shrinking row update.
    counts = Counter()
    for west in range(256):
        for east in range(256):
            r = west + (east << 9)
            left, event = r & 1, run5or6(r << 4)
            for j in range(1, 9):
                r ^= (r >> 1) | (r >> 2)
                actual = r >> (8-j) & 1
                if j == 8:
                    assert actual == left ^ event
                    counts[left, event] += 1
                if actual != j % 2:
                    break
    print("White cones reaching seven changes, by (-8, run)", sorted(counts.items()))


def examples():
    rows = list(seed(65536+12))
    def x(t, i):
        return bit(rows[t], i)
    def same(t, n):
        return all(x(t+j, 0) == x(t, 0) ^ (j & 1) for j in range(1, n+1))
    def pulse(t):
        return (1-x(t, 0)) & x(t, 1)
    examples, counts = {}, Counter()
    def add(key, t):
        examples.setdefault(key, t)
        counts[key] += 1
    for t in range(65536):
        c = x(t, 0)
        if same(t, 7) and not c:
            a, b = x(t, -8), run5or6(rows[t])
            assert x(t+8, 0) == a ^ b
            add(f"eight {a}{b}", t)
        if same(t, 8):
            assert x(t, -8) == (pulse(t+5) + pulse(t+7) + pulse(t+2)*pulse(t+6))
            assert (1-x(t+7, -1)) == pulse(t+7)
        if same(t, 11):
            assert pulse(t+7) == (x(t, -8) & x(t+2, -8) & (1-x(t+3, -8)))
            add("decoder "+str(pulse(t+7)), t)
        if c and same(t, 3):
            y = x(t, 2) & (1-x(t+2, 2))
            assert x(t+3, 1) == y
            assert x(t+4, 0) == (x(t+2, -2) == y)
            add(f"four {x(t+2,-2)}{y}", t)
        block = ''.join(str(x(t+j, -8)) for j in range(4))
        if block in ('0110','1111','1001'):
            assert not same(t, 11)
            add(block, t)
    print("seed starts 0..65535 (key, count, earliest)")
    for key in sorted(counts):
        print(key, counts[key], examples[key])
    # Compare all pairs that already passed the same d-1 updates,
    # for even d. A difference reaching -1 must be met by one at +1.
    for d in range(4,13,2):
        starts = [t for t in range(4096) if x(t, 0) and same(t, d-1)]
        cases = Counter()
        pairs = {}
        for a, b in product(starts, repeat=2):
            if a >= b or (rows[a] ^ rows[b]) >> (12-d) & ((1 << d)-1) != 1:
                continue
            for j in range(d):
                assert (rows[a+j] ^ rows[b+j]) >> (12-d+j) & ((1 << (d-j))-1) == 1
            assert x(a+d-1, -1) != x(b+d-1, -1)
            both = x(a+d, 0) == x(b+d, 0)
            assert both == (x(a+d-1, 1) != x(b+d-1, 1))
            for t in (a, b):
                assert x(t+d-1, 1) == (x(t+d-4, 2) & (1-x(t+d-2, 2)))
            key = sum(x(t+d, 0) for t in (a,b))
            cases[key] += 1
            pairs.setdefault(key,(a,b))
        print("depth", d, "candidates", len(starts), "pairs by number passing", sorted(cases.items()), pairs)


if __name__ == '__main__':
    trials()
    examples()
