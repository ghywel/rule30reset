"""Certify the least odd common real/2-adic denominator for singleton damage prefixes."""

from fractions import Fraction
from math import ceil, floor


def singleton_damage(n):
    """Compute D_t=c_t XOR c_(t+1), then check the two physical one-flip rows."""
    packed = 1
    centre = []
    for t in range(n + 1):
        centre.append((packed >> t) & 1)
        packed = (packed << 2) ^ (packed | (packed << 1))
    word = [a ^ b for a, b in zip(centre, centre[1:])]

    def step(row):
        return {
            j for j in range(min(row) - 1, max(row) + 2)
            if (j-1 in row) ^ ((j in row) or (j+1 in row))
        }

    # A goes to the same column sequence as the singleton: verify, without assuming
    # A and the singleton agree elsewhere.
    first, second = {0, 1}, {-1, 0, 1}
    for t, bit in enumerate(word):
        assert (0 in first) == centre[t] and (0 in second) == centre[t + 1]
        assert ((0 in first) ^ (0 in second)) == bit
        first, second = step(first), step(second)
    return word


def interval(word):
    n = len(word)
    total = sum(bit * 2**i * 3**(n-1-i) for i, bit in enumerate(word))
    power_two, power_three = 2**n, 3**n
    residue = total * pow(power_three, -1, power_two) % power_two
    left, rem = divmod(total - power_three * residue, power_two)
    assert rem == 0
    return Fraction(left, power_three), Fraction(left+1, power_three), residue, total


def add_multiple(left, right, count):
    return Fraction(left.numerator + count * right.numerator,
                    left.denominator + count * right.denominator)


def gap(point, other):
    """Oriented numerator of point minus other (without denominator cancellation)."""
    return point.numerator * other.denominator - other.numerator * point.denominator


def least_odd(lo, hi):
    """Accelerated Stern--Brocot search, including both endpoints."""
    integer = ceil(lo)
    if integer <= hi:
        return Fraction(integer)
    left = Fraction(floor(lo))
    right = left + 1
    while True:
        middle = add_multiple(left, right, 1)
        if middle < lo:
            count = (gap(lo, left) - 1) // gap(right, lo)
            left = add_multiple(left, right, count)
        elif middle > hi:
            count = (gap(right, hi) - 1) // gap(hi, left)
            right = add_multiple(right, left, count)
        else:
            break
    if middle.denominator % 2:
        return middle

    # Both Farey parents have odd denominators. The first mediant of either
    # parent against the even middle that enters the interval is odd.
    choices = []
    if lo < middle:
        count = ceil(Fraction(gap(lo, left), gap(middle, lo)))
        choices.append(add_multiple(left, middle, count))
    if middle < hi:
        count = ceil(Fraction(gap(right, hi), gap(hi, middle)))
        choices.append(add_multiple(right, middle, count))
    return min(choices, key=lambda x: (x.denominator, x))


def next_farey(value, order):
    p, q = value.as_integer_ratio()
    base = (-pow(p, -1, q)) % q if q > 1 else 0
    d = base + (order-base) // q * q
    return Fraction((p*d+1)//q, d)


def check_minimum(lo, hi, winner):
    """Independent verification with stdlib continued fractions and a Farey successor."""
    assert lo <= winner <= hi and winner.denominator % 2 == 1
    order = winner.denominator - 1
    if order == 0:
        return None
    first = lo.limit_denominator(order)
    if first < lo:
        first = next_farey(first, order)
    # A closest bounded approximation has no bounded fraction between it and lo.
    assert first >= lo
    if first > hi:
        return None
    assert first.denominator % 2 == 0
    assert next_farey(first, order) > hi
    return first.denominator


def height(word):
    lo, hi, r, total = interval(word)
    u = least_odd(lo, hi)
    exception = check_minimum(lo, hi, u)
    n = len(word)
    z = r + 2**n * u
    a, b = z.as_integer_ratio()
    assert b == u.denominator and b % 2 == 1
    slack = 3**n * a - b * total
    assert 0 <= slack <= 2**n * b and slack % 2**n == 0
    return a, b, exception


if __name__ == "__main__":
    bits = singleton_damage(96)
    print("n | numerator a | least odd denominator b | smaller even exception for u")
    for width in (16, 24, 32, 48, 64, 96):
        print(width, *height(bits[:width]), sep=" | ")
