"""Replay the finite coordinates, full-line damage and rational denominator checks."""

from fractions import Fraction
from itertools import product


def rule(left, middle, right):
    return left ^ (middle | right)


def rails(west, steps):
    row = west[:]
    first, second = [], []
    for _ in range(steps):
        first.append(row[0])
        second.append(row[1])
        row = [rule(l, m, r) for l, m, r in zip(row[2:], row[1:], row)]
    return first, second


def residue(word):
    modulus = 1 << len(word)
    total = 0
    inv_three = pow(3, -1, modulus)
    for digit in reversed(word):
        total = (2 * total - digit) * inv_three % modulus
    return total


def parity_prefix(integer, steps):
    out = []
    for _ in range(steps):
        parity = integer % 2
        out.append(parity)
        integer = (3 * integer + parity) // 2
    return out


def check_rails(steps):
    codes = set()
    finite_responses = 0
    for western_word in product((0, 1), repeat=2 * steps):
        west = list(western_word)
        first, second = rails(west, steps)
        coord = residue(first), residue(second)
        assert parity_prefix(coord[0], steps) == first
        assert parity_prefix(coord[1], steps) == second
        codes.add(coord)

        low, low_second = rails([0] + west, steps)
        high, high_second = rails([1] + west, steps)
        assert low_second == high_second == first
        for d in (low, high):
            assert d[1:] == [rule(c, b, e) for c, b, e in zip(second, first, d)][:-1]
        if 1 not in first:
            assert all(a != b for a, b in zip(low, high))
            continue

        miss = first.index(1)
        assert miss == (coord[0] & -coord[0]).bit_length() - 1
        assert all((a != b) == (t <= miss) for t, (a, b) in enumerate(zip(low, high)))
        signed = sum(
            Fraction(-((-1) ** sum(second[:t])) * (2**t), 3 ** (t + 1))
            for t in range(miss + 1)
        )
        assert signed.denominator == 3 ** (miss + 1)
        modulus = 1 << steps
        assert (
            (residue(high) - residue(low)) * signed.denominator - signed.numerator
        ) % modulus == 0
        finite_responses += 1
    assert len(codes) == 4**steps
    return len(codes), finite_responses


def advance(row):
    # The returned word contains just the inner sites, whose full cones are known.
    return [rule(l, m, r) for l, m, r in zip(row, row[1:], row[2:])]


def check_physical(steps):
    for west in product((0, 1), repeat=2 * steps):
        gate, _ = rails(west, steps)
        # Singleton flip at 0, with the same alternating eastern background in each row.
        clean = list(reversed(west)) + [0] + [i % 2 for i in range(2 * steps)]
        dirty = clean[:]
        dirty[len(west)] = 1
        reached = 1
        for t in range(steps + 1):
            # Cropping moves the left array endpoint one site right each tick.
            index = len(west) - 2 * t
            assert clean[index] ^ dirty[index] == reached
            if t < steps:
                assert clean[index - 1] == dirty[index - 1] == gate[t]
                reached &= 1 - gate[t]
                clean, dirty = advance(clean), advance(dirty)


def check_recentering():
    # All common western inputs and all four pairs of bits following the first defect.
    for cells in product((0, 1), repeat=10):
        c, b = cells[:2]
        clean, dirty = [c, b, 0, *cells[2:6], 0, 0], [c, b, 1, *cells[6:], 0, 0]
        new_clean, new_dirty = advance(clean), advance(dirty)
        mismatch = next(i for i, (x, y) in enumerate(zip(new_clean, new_dirty)) if x != y)
        if b == 0:
            assert mismatch == 0
        else:
            assert mismatch >= 1 and new_clean[0] == 1 - c
            if mismatch > 1:
                assert new_clean[1] == 0


def check_passage_bound():
    # A finite word extends to a real-admissible itinerary iff its zero extension passes.
    # Track its exact numerator with the common denominator 3^length.
    survivors = [(0, 0)]
    denom = 1
    for n in range(1, 25):
        new = []
        for num, ones in survivors:
            for bit in (0, 1):
                next_num = bit * denom + 2 * num
                if 2 * next_num < 3 * denom:
                    new.append((next_num, ones + bit))
        survivors = new
        denom *= 3
        assert max(ones for _, ones in survivors) == n // 3 + 1
    assert Fraction(1, 3) / (1 - Fraction(2, 3)**3) == Fraction(9, 19)
    return len(survivors)


if __name__ == "__main__":
    count, finite = check_rails(6)
    check_physical(6)
    check_recentering()
    print(f"{count} distinct pairs of residues mod 64; {finite} exact finite responses")
    print("4,096 two-row physical evolutions; 1,024 one-tick recentering windows")
    print(f"Exact count bound attained at every width through 24; {check_passage_bound():,} words at 24")
