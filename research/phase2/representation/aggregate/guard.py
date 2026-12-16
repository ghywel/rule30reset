"""Centre certificates from partial signed sums. The reader supplies only
an aggregate over the requested half-open interval of depths at a tick.
"""
from blocks import low


def certify(n, g, read):
    """Return (centre or None, tuple of XORs with sites 1..g, count omitted).

    read(t, l, u) returns sum H_j(t)*(-2)**j on [l,u).
    All larger depths vanish at centre precision. For the shallower omitted
    depths take the whole interval of possible signed readings.
    """
    if not 1 <= g <= n:
        raise ValueError("need 1 <= guard <= horizon")
    base = 1 << n
    lower = upper = (pow(3, n, 2*base) - low(n)) % (2*base)
    omitted = 0
    weight = 2
    for t in range(n-1, -1, -1):
        u = min(n, 2*t+1)
        # Choose maximal l with weight * 2**l <= 2**(n-g) / n,
        # or l=0 if no digit fits.
        l = min(u, max(0, n-g-((weight*n-1).bit_length())))
        omitted += l
        if l < u:
            value = (weight * read(t,l,u)) % (2*base)
            lower -= value
            upper -= value
        lower -= weight * (low(l)+(1 << l)-1)
        upper -= weight * low(l)
        weight *= 3
    assert upper-lower < 1 << (n-g)
    if lower//base == upper//base:
        return (lower//base) & 1, (), omitted
    boundary = (upper//base) & 1
    return None, tuple(boundary ^ ((n-i) & 1) for i in range(1, g+1)), omitted


def resolve(link, i, colour):
    """Given the XORs and an independent east reading, recover the centre."""
    if not 1 <= i <= len(link):
        raise ValueError("choose a linked eastern site")
    return link[i-1] ^ colour


def from_bands(n, read):
    """One signed band per tick, no terminal state, no individual-mark callback."""
    if n < 1:
        return 1, 0, False
    last = 0

    def keep_last(t, l, u):
        nonlocal last
        x = read(t, l, u)
        if t == n-1:
            last = x
        return x

    bit, link, omitted = certify(n, min(n, 5), keep_last)
    if bit is not None:
        return bit, omitted, False
    # If n<5 the interval has width <1 and cannot straddle a threshold.
    assert n >= 5
    # The top digit of the last signed band is H_{n-1}(n-1).
    j = n-1
    marked = int(last < low(j) or last >= low(j)+(1 << j))
    return resolve(link, 1, 1-marked), omitted, True
