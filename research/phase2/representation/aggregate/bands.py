"""Reference supplier for guard.from_bands using only top rows 0..n-1.
The callback gets one request for a signed interval at each tick.
It does not simulate isolated-white masks. It DOES evolve earlier cells.
"""
from blocks import combine, table
from guard import from_bands


def band(row, l, u, width=8):
    """Signed sum on [l,u) from the scalar tables of height one."""
    coeffs = []
    for i in range(l, u, width):
        k = min(width, u-i)
        x = (row >> i) % (1 << k)
        x -= 2*(x & (2*((1 << (2*((k+1)//2)))-1)//3))
        b, c = ((row << 1) >> i) & 1, ((row << 2) >> i) & 1
        d = b-c+b*c
        offset, corrections = table(k, 1)
        coeffs.append(corrections[3*x-d-offset])
    return (-2)**l * combine(coeffs, width)


def centre(n):
    if n < 1:
        return 1, 0, False
    rows = [1]
    for _ in range(n-1):
        r = rows[-1]
        rows.append((r ^ ((r << 1) | (r << 2))) % (1 << n))
    return from_bands(n, lambda t,l,u: band(rows[t], l, u))


if __name__ == "__main__":
    # Replay on 1..1024, using precomputed input rows for the interval callbacks.
    rows = [1]
    for _ in range(1024):
        r = rows[-1]
        rows.append(r ^ ((r << 1) | (r << 2)))
    ties = []
    # Here a separate simulator supplies each requested interval sum.
    # Individual requested intervals are evaluated with band() at selected n below.
    from check import weight
    direct = [r & ~(r << 1) & (r << 2) for r in rows[:-1]]
    for n in range(1, 1025):
        bit, omitted, tied = from_bands(n, lambda t,l,u:
                                       weight(direct[t] & ((1 << u)-(1 << l))))
        if tied:
            ties.append(n)
        if n <= 128 or tied or n == 1024:
            assert centre(n) == (bit, omitted, tied)
        assert bit == (rows[n] >> n) & 1
    print("1024 horizons, ties", ties)
    for n in (67, 1024, 4096):
        got = centre(n)
        if n > 1024:
            from blocks import aggregate
            assert aggregate(n)[1] == got[0]
        print(n, "centre, omitted, tie resolved", got)
