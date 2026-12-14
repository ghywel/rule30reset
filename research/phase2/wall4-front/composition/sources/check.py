"""Independent reference in fixed spatial coordinates. Tests fixed by R163."""
from functools import reduce
from itertools import product
from operator import xor
from predict import compile_births, evaluate, natural, period

O = 256


def unit(i):
    return 1 << (O + i)


def ones(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def step(x):
    return (x << 1) ^ (x | (x >> 1))


def direct(x, d, ticks):
    """Explicit list of individual responses on the original evolving row."""
    waves, y = list(ones(d)), x ^ d
    for _ in range(ticks):
        total = reduce(xor, waves, 0)
        assert total == x ^ y
        b = total & (total >> 1)
        for w in waves:
            b ^= w & (w >> 1)
        yield b
        z = step(x)
        waves = [step(x ^ w) ^ z for w in waves] + list(ones(b))
        x, y = z, step(y)


def prefix(x, r, depth):
    return sum(int(bool(x & unit(r-j))) << j for j in range(depth+1))


def compare(x, d, r, depth, steps):
    p = compile_births(prefix(x, r, depth), prefix(d, r, depth), depth)
    for h, row in enumerate(direct(x, d, steps), 1):
        assert prefix(row, r+h, depth) == evaluate(p, h), (x, d, h)
    return p


def main():
    for x, d in product(range(16), repeat=2):
        compare(x << O, d << O, 3, 9, 32)
    print("All 256 four-site pairs through tick 32, depths 0..9.")

    x = unit(0)
    for age in range(16):
        d = x ^ step(x)
        r = age + 1
        assert tuple(z & 8191 for z in natural(age, 12)) == (prefix(x, r, 12), prefix(d, r, 12))
        p = compare(x, d, r, 12, 64)
        for t in range(64):
            val = evaluate(p, t+1)
            assert val >> 2 & 1 == age & 1
            assert val >> 3 & 1 == (age | t) & 1
            # R163 missed the carry into the second bit at odd age and odd t.
            assert val >> 4 & 1 == (age + t) >> 1 & 1
            if age == t == 1:
                assert (val >> 4 & 1) != ((age ^ t) >> 1 & 1)
        x = step(x)
    print("16 actual changes through tick 64, depths 0..12, plus age-bit tests.")

    x = unit(0)
    p = compare(x, unit(-1) ^ unit(1), 1, 16, 128)
    assert p[:6] == [set(), set(), set(), {1}, {2}, {2, 4, 6}]
    assert p[6] == {4, 5, 6, 7, 8}
    print("Seed pair through tick 128. Depth 6 support", sorted(p[6]))
    print("Depth, binomial terms, least period")
    for j, terms in enumerate(p):
        print(j, len(terms), period(terms))
    print("At tick 10^30+37, births at depths",
          [j for j in range(17) if evaluate(p, 10**30+37) >> j & 1])

    centre = []
    for m in range(1, 65):
        centre.append(bool(x & unit(0)))
        x = step(x)
        rows = list(direct(unit(0), unit(-m) ^ unit(0), m))
        r = m // 2
        expect = unit(-r-1) if m % 2 else unit(-r) | (unit(-r-1) if r % 2 else 0)
        assert not any(rows[:r]) and rows[r] == expect
        assert bool(rows[-1] & unit(-1)) == centre[-1]
        left = list(direct(unit(0), unit(-2*m) ^ unit(-m), m))[-1]
        both = list(direct(unit(0), unit(-m) ^ unit(m), m))[-1]
        assert bool(left & unit(-m-1)) ^ bool(both & unit(-1)) == centre[-1]
    print("First birth, erased seed and two seed-preserving queries, m=1..64.")

    for base, d, a in product(range(16), range(16), range(-1, 4)):
        x, mask = base << O, d << O
        left = direct(x, mask, 12)
        right = direct(x, mask ^ unit(a), 12)
        y = x ^ mask
        for t, (b, c) in enumerate(zip(left, right)):
            assert (b ^ c) >> (O+a+t+1) == 0
            assert bool((b ^ c) & unit(a+t)) == bool((x ^ y) & unit(a+t+1))
            x, y = step(x), step(y)
    print("Leading birth difference on 1,280 triples through tick 12.")


if __name__ == "__main__":
    main()
