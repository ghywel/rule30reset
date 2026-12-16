"""Combine Rule 30's signed 101 corrections. No row, 101 or mask evaluator.

Run with a target time. The default computes C modulo 2**n. Use --full
for C in Z. Table construction is composition of small integer functions.
"""
from functools import cache


def low(w):
    """Least number representable with w negabinary bits."""
    return -2 * ((1 << (2 * (w // 2))) - 1) // 3


@cache
def table(w, h):
    """One integer C for each consecutive S=3**h * X-D. Return offset and tuple."""
    assert w > 0 and h > 0
    if w == h == 1:
        # In order -1,0,1,2,3,4. Only the last input is reduced by 2.
        return -1, (0, 0, 0, 0, 0, 1)
    q = 3**h
    start = q * low(w) - q // 2
    values = []
    if w >= h:
        # Adjacent widths. The quotient from the first packed output
        # is the balanced ternary input to the second.
        u = w // 2
        p = (-2)**u
        lo = low(u)
        i, left = table(u, h)
        j, right = table(w-u, h)
        for s in range(start, start + q * 2**w):
            x = (s + q//2) // q
            a = lo + (x-lo) % abs(p)
            r = s + q * (a-x)
            c = left[r-i]
            y = lo + (r-2*c-lo) % abs(p)
            e = (y-r+2*c) // p
            values.append(c + p * right[q * ((x-a)//p) - e - j])
    else:
        # Adjacent times. The first output's binary residue becomes
        # the next input. Split the side word by balanced division.
        v = h // 2
        b = 3**(h-v)
        lo = low(w)
        i, before = table(w, v)
        j, after = table(w, h-v)
        for s in range(start, start + q * 2**w):
            r = (s + b//2) // b
            c = before[r-i]
            y = lo + (r-2*c-lo) % (1 << w)
            values.append(b*c + after[b*y + s-b*r - j])
    return start, tuple(values)


def combine(coeffs, w):
    """Sum c[i]*(-2)**(w*i) with bounded carries and byte packing."""
    carry = buf = bits = 0
    out = bytearray()
    for i, c in enumerate(coeffs):
        carry += -c if (i*w) % 2 else c
        buf |= (carry % (1 << w)) << bits
        carry >>= w
        bits += w
        while bits >= 8:
            out.append(buf & 255)
            buf >>= 8
            bits -= 8
    return int.from_bytes(out, 'little') + ((buf + (carry << bits)) << (8*len(out)))


def aggregate(n, w=8, h=5, full=False):
    """Seed C, centre bit and tile count. Never request the terminal row."""
    if n < 0 or min(w, h) < 1:
        raise ValueError("need n >= 0, w,h >= 1")
    if n == 0:
        return 0, 1, 0
    width = 2*n-1 if full else n
    top = [1] + [0] * ((width-1)//w)
    total = calls = 0
    for t in range(0, n, h):
        height = min(h, n-t)
        q = 3**height
        side = 0
        coeffs = []
        # Remaining entries have a white past up to this slab.
        limit = min(len(top), (2*(t+height))//w+1)
        for i in range(limit):
            k = min(w, width-i*w)
            offset, corrections = table(k, height)
            s = q * top[i] - side
            c = corrections[s-offset]
            coeffs.append(c)
            calls += 1
            # For the very last tile neither exit is needed.
            if t+height == n and i+1 == limit:
                continue
            z = s-2*c
            y = low(k) + (z-low(k)) % (1 << k)
            if t+height < n:
                top[i] = y
            side = (y-z) // ((-2)**k)
        total = q*total + combine(coeffs, w)
        if not full:
            total %= 1 << n
    # Complete residue interval, including the sign of the top place.
    x = pow(3, n, 1 << (n+1)) - 2*total
    m = low(n+1)
    center = int(m + (x-m) % (1 << (n+1)) != low(n) + (x-low(n)) % (1 << n))
    return total, center, calls


if __name__ == '__main__':
    import argparse
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("n", type=int)
    args.add_argument("--full", action="store_true")
    cfg = args.parse_args()
    total, center, calls = aggregate(cfg.n, full=cfg.full)
    print("C =", hex(total), "centre =", center, "tiles =", calls)
