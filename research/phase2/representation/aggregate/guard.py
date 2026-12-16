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
