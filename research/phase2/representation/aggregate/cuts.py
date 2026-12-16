"""Closed cycle evaluation and inversion for the left cut, plus low bits
for the whole seed sum. No 101 masks. See wedge.md and README.md.
"""
from fractions import Fraction


def coefficient(w):
    """Return C_w, transient and period. Cost depends on w, not the horizon."""
    if w < 0:
        raise ValueError("negative width")
    seen, terms = {}, []
    state = 1
    while state not in seen:
        t = len(terms)
        seen[state] = t
        b, c = (state >> w) & 1, state >> (w+1)
        digit = 4*b*c-2*b-c
        terms.append(Fraction(-2)**(2*t-w-1) * digit / 3**(t+1))
        state = ((state << 2) ^ ((state << 1) | state)) % (1 << (w+2))
    start = seen[state]
    length = len(terms)-start
    g = sum(terms[:start]) + sum(terms[start:]) / (1-Fraction(4,3)**length)
    return (1-g)/2, start, length


def wedge_residue(coeff, n, w, bits=None):
    """A_w(n) mod 2**bits using C_w. Default precision is n."""
    if bits is None:
        bits = n
    if not (0 <= w and 0 <= bits <= 2*n-w+1):
        raise ValueError("precision exceeds tail guarantee")
    m = 1 << bits
    return (pow(3, n, m) * coeff.numerator * pow(coeff.denominator, -1, m)) % m


def decode(aw, n):
    """D_n and D_{n+1} at every age 0..n, from A_n(n) mod 2**n."""
    if n < 1:
        raise ValueError("need n >= 1")
    m = 1 << (n+1)
    r = (pow(3, n, m) - 2*aw) % m
    pairs = [(0, 0)] * ((n+1)//2)
    for t in range(len(pairs), n+1):
        e = 2*t-n-1
        scale = pow(3, n-1-t, m)
        if e == -1:
            pairs.append((1, 0))
            r = (r-scale) % m
        else:
            power = (-2)**e
            assert r % power == 0
            residue = (r//power * scale) % 4  # odd numbers invert themselves mod 4
            b, c = [(0,0), (1,1), (1,0), (0,1)][residue]
            pairs.append((b,c))
            r = (r-power*scale*(4*b*c-2*b-c)) % m
    assert r == 0
    return pairs


def near(n, bits):
    """C(n) mod 2**bits via the closer side of a guaranteed clock return.
    The number of simulated prefix updates is also returned, negative if inverse.
    """
    if n < 0 or bits < 0:
        raise ValueError("need nonnegative arguments")
    p = 1 << (1 if bits == 1 else (2*bits+1)//3)
    s = n % p
    if 2*s > p:
        s -= p
    r, m = 1, 1 << (bits+1)
    for _ in range(abs(s)):
        if s >= 0:
            r = (r ^ ((r << 1) | (r << 2))) % m
        else:
            # Recover parents from the shallow end.
            parent = 0
            for j in range(bits+1):
                value = ((r >> j) ^ ((parent << 1 | parent << 2) >> j)) & 1
                parent |= value << j
            r = parent
    x = r - 2*(r & ((1 << (2*((bits+2)//2))) - 1)//3 * 2)
    return ((pow(3, n, m)-x) % m)//2, s
