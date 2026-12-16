"""Stream n retained signed bands into a small modular accumulator.

The contribution of each band is rounded down independently. Products
inside the reduction may still require n-bit arithmetic. See phase.md.
"""
from blocks import low


def stream(n, read):
    """Use only read(t,l,u), in increasing time order. Require n >= 5."""
    if n < 5:
        raise ValueError("need n >= 5")
    size = 1 << (n+1)
    shift = max(0, n-6-n.bit_length())  # n.bit_length() = ceil(log2(n+1))
    modulus = size >> shift
    accum = ((pow(3,n,size) - low(n)) >> shift) % modulus
    omitted = 0
    for t in range(n):
        weight = 2 * 3**(n-1-t)
        u = min(n, 2*t+1)
        l = min(u, max(0, n-6-(weight*n-1).bit_length()))
        omitted += l
        band = read(t, l, u) if l < u else 0
        upper = band + low(l) + (1 << l) - 1
        accum = (accum + ((-weight*upper) >> shift)) % modulus
    q = accum >> (n-5-shift)
    assert 0 <= q < 64
    if q % 32 != 31:
        return q//32, q, None, omitted
    # Only a tie needs the top digit of the last supplied band.
    j = n-1
    marked = int(not (low(j) <= band < low(j) + (1 << j)))
    correction = (1-marked) ^ (j & 1)
    return ((q+1)//32 - correction) % 2, q, marked, omitted


def centre(n):
    """Supply bands with the height-one transfer. No terminal-row evaluation."""
    from bands import band
    if n < 5:
        from blocks import aggregate
        return aggregate(n)[1]
    r = 1

    def read(t, l, u):
        nonlocal r
        b = band(r, l, u)
        if t < n-1:
            r = (r ^ ((r << 1) | (r << 2))) % (1 << n)
        return b

    return stream(n, read)[0]


if __name__ == "__main__":
    from check import weight
    rows = [1]
    for _ in range(4096):
        r = rows[-1]
        rows.append(r ^ ((r << 1) | (r << 2)))
    masks = [r & ~(r << 1) & (r << 2) for r in rows[:-1]]
    ties = []
    for n in [*range(5, 1025), 4096]:
        bit, q, mark, omitted = stream(n, lambda t,l,u:
            weight(masks[t] & ((1 << u)-(1 << l))))
        if mark is not None:
            ties.append((n,q,mark,bit))
        if n <= 128 or mark is not None or n >= 1024:
            assert centre(n) == bit
        assert bit == (rows[n] >> n) & 1
        if n in (67, 1024, 4096):
            print(n, "bit q mark omitted", bit, q, mark, omitted)
    print("ties (n, q, mark, centre)", ties)
