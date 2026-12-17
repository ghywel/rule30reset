"""Forecast Rule 30 from one row. Integer bit strings use bit zero at the east edge.
A negative-base value is obtained by neg(). No external package is required.
"""
from dataclasses import dataclass


def mask(n):
    return (1 << n) - 1


def neg(bits):
    """Signed value of a string with bit j worth (-2)**j."""
    assert bits >= 0
    odd = (mask(bits.bit_length() // 2 * 2) // 3) << 1
    return (bits ^ odd) - odd


def v2(x):
    """The special value None means an infinite run."""
    return (x & -x).bit_length()-1 if x else None


def distance(signed_east, width):
    if signed_east == 0:
        return None
    top = (3 * abs(signed_east)).bit_length() - 1
    j = top - ((top & 1) ^ int(signed_east < 0))
    assert 0 <= j < width
    return width - j


@dataclass(frozen=True)
class Parts:
    wheel: int
    gap: int
    pin: int
    east: int
    g: int
    width_east: int

    def west(self):
        return self.pin - 2*self.gap + (-2)**(self.g+1)*self.wheel

    def first(self):
        return first(self.west(), self.pin, distance(self.east, self.width_east))


def split(w, e, width_east, g):
    """w has the pin in bit zero. e has site +1 at bit width_east-1."""
    assert 0 <= e < (1 << width_east) and w >= 0 and g >= 0
    return Parts(neg(w >> (g+1)), neg((w >> 1) & mask(g)), w & 1,
                 neg(e), g, width_east)


def phase(west, p=16):
    """Western prefix in isolation, shallowest wheel at highest bit."""
    for _ in range(p):
        west = (west >> 2) ^ ((west >> 1) | west)
    return west


def gap(w, p=16):
    west = w >> 1
    return (west ^ phase(west, p)).bit_length()


def first(W, pin, D):
    if pin:
        return v2(3*W+1)
    if D is None:
        return v2(W)
    return v2(3*W - (-1 if D % 2 else 5)*(-2)**D)


def clock(bits, steps, n):
    """Right-edge clock at n-bit precision. Remove inert low zeros first."""
    bits &= mask(n)
    if not bits:
        return 0
    active = n - v2(bits)
    # OddEdgePeriods.five_mul_prefix_exp_le and the elementary triangular bound.
    steps %= 1 << min(active-1, (3*active+6)//5)
    for _ in range(steps):
        bits = (bits ^ ((bits << 1) | (bits << 2))) & mask(n)
    return bits


def cap(pin, r, D):
    """Number of extra digits, their raw bits, final B1 correction."""
    if pin or (D is not None and r-D >= 2):
        p = int((r+pin) % 2 == 0)
        return 3, 1 + 6*p, 0
    if D is None or D > r:
        return 1, 1, 0
    if D == r:
        return 0, 0, 0
    return 2, 1 + 2*int(r % 2 == 0), 1


def break_west(w, r, D, h):
    """Bits from the new centre through h cells west at the first change."""
    assert h >= 0 and r >= 1
    n, suffix, fix = cap(w & 1, r, D)
    z = clock(((w >> (r+1)) << n) | suffix, r, h+n)
    return ((((z >> n) ^ fix) & mask(h)) << 1) | (1-(w & 1))


def second(w, r, D):
    """Length of the next run from the four signed formulas, doubling precision."""
    if w & 1:
        assert r >= 9 or D == 2
    n, suffix, _ = cap(w & 1, r, D)
    y = ((w >> (r+1)) << n) | suffix
    const = (-2, 1, -17, 7)[n]
    h = 4
    while True:
        z = clock(y, r+(w & 1), h+n)
        valuation = v2(3*neg(z)+const)
        if valuation is not None and valuation < h+n:
            return valuation + 1 - n
        h *= 2


def known_lengths(w, D):
    """Guaranteed run lengths from west, pin and D. Last entry ends at a switch."""
    pin = w & 1
    r = first(neg(w), pin, D)
    if r is None:
        return ()
    if pin and r < 9 and D != 2:
        return (r,)
    s = second(w, r, D)
    if pin:
        # At the new white start the east has D=2. Get its first two runs.
        h = 4
        while True:
            w2 = break_west(w, r, D, s+h)
            w3 = break_west(w2, s, 2, h)
            b = v2(3*neg(w3)+1)
            if b is not None and b <= h:
                return r, s, b
            h *= 2
    # After a white and a black run, the next eastern distance may also be fixed.
    if s >= 9 or D == r+2:
        d2 = 2
    elif D is not None and r-D+1 >= 15:
        d2 = (0, 3, 1, 5, 1)[s] if s <= 4 else 2
    else:
        return r, s
    h = 4
    while True:
        w2 = break_west(w, r, D, s+h)
        w3 = break_west(w2, s, None, h)
        a = first(neg(w3), 0, d2)
        if a is not None and a < h:
            w4 = break_west(w3, a, d2, h-a)
            b = v2(3*neg(w4)+1)
            if b is not None and a+b <= h:
                return r, s, a, b
        h *= 2


def reverse(x, n):
    return int(format(x, '0%db' % n)[::-1], 2) if n else 0


def break_east(e, width, pin, r, D, h):
    """First h eastern cells after a run. Return +1 as bit zero."""
    if not h:
        return 0
    def take(start, size):
        last = start + size - 1
        raw = (e >> (width-last)) if last <= width else (e << (last-width))
        return reverse(raw & mask(size), size)
    if pin:
        if r >= 9*((h+1)//2):
            return sum(1 << j for j in range(1,h,2))
        z, steps = take(1, h+r), r
    else:
        if D is None or D > r+h:
            return 0
        lag = r-D+1
        if lag >= 9*(h//2):
            return sum(1 << j for j in range(0,h,2))
        size = h+lag
        z = take(D, size)
        # The isolated eastern leading one moves west until it reaches +1.
        limit = min(r, D-1)
        seen = {}
        t = 0
        while t < limit:
            if z in seen:
                period = t-seen[z]
                limit = t+(limit-t) % period
                if limit == t:
                    break
                seen.clear()
            seen[z] = t
            z = ((z << 2) ^ ((z << 1) | z)) & mask(size)
            t += 1
        if lag < 0:
            return z << (-lag)
        steps = lag
    for i in range(steps):
        z = (((z << 1) | pin) ^ (z | (z >> 1))) & mask(h+steps-1-i)
    return z


def after(w, e, width, h):
    """First departure time and the centre word from departure through h more."""
    D = distance(neg(e), width)
    r = first(neg(w), w & 1, D)
    if r is None:
        return None, ()
    left = break_west(w, r, D, h)
    right = break_east(e, width, w & 1, r, D, h)
    z = (left << h) | reverse(right,h)
    out = []
    for j in range(h, -1, -1):
        out.append((z >> j) & 1)
        z = (z >> 2) ^ ((z >> 1) | z)
    return r, tuple(out)


def seed(t):
    row = 1
    for _ in range(t):
        row ^= (row << 1) | (row << 2)
    return row >> t, row & mask(t)


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('age', type=int)
    ap.add_argument('--after', type=int, default=6)
    args = ap.parse_args()
    if args.age < 0 or args.after < 0:
        ap.error('age and forecast width must be nonnegative')
    t = args.age
    w, e = seed(t)
    parts = split(w, e, t, gap(w))
    print('Signed parts at age', t, parts)
    d = distance(parts.east,t)
    print('Nearest black east', d)
    print('Successive run lengths from west and D', known_lengths(w,d))
    r, word = after(w,e,t,args.after)
    print('Centre from tick', t+r, ''.join(map(str,word)))
