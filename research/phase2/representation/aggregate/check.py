"""Independent scalar controls for blocks.py. Python 3.10+."""
from hashlib import sha256
from itertools import product

from blocks import aggregate, low, table


def rectangle(top, side):
    # A direct cell simulator. Use b,c = 00,10,01 to realize d=0,1,-1.
    row = list(top)
    out = total = 0
    for d in side:
        b, c = int(d == 1), int(d == -1)
        change = 0
        for j, a in enumerate(row):
            if (a, b, c) == (1, 0, 1):
                change += (-2)**j
            row[j] = a ^ (b | c)
            c, b = b, a
        out = 3*out + (b if b else -c)
        total = 3*total + change
    return total, row, out


def signed(xs):
    return sum(x*(-2)**i for i, x in enumerate(xs))


def ternary(ds):
    acc = 0
    for d in ds:
        acc = acc*3 + d
    return acc


def tiles():
    count = 0
    for w in range(1, 6):
        for h in range(1, 6):
            offset, cs = table(w, h)
            seen = set()
            for side in product((-1, 0, 1), repeat=h):
                d = ternary(side)
                sums = 0
                for top in product((0, 1), repeat=w):
                    s = 3**h*signed(top)-d
                    c, row, e = rectangle(top, side)
                    sums += c
                    assert cs[s-offset] == c
                    z = s-2*c
                    y = low(w)+(z-low(w))%(1 << w)
                    assert (y, (y-z)//(-2)**w) == (signed(row), e)
                    count += 1
                    seen.add(s)
                if w == 2:
                    assert sums == -2*d
            assert seen == set(range(offset, offset+len(cs)))
    print(count, "tiles, both exits and width-two average OK")


def weight(mask):
    # Treat the odd places as negative.
    odd = ((1 << (mask.bit_length() + mask.bit_length()%2))-1)//3 * 2
    return mask - 2*(mask & odd)


def undo(x, n):
    # Actual negabinary digits, then inverse Rule 30 without side information.
    r = 0
    for j in range(n+1):
        r |= (x & 1) << j
        x = (x-(x & 1))//-2
    return r


def seeds():
    cases = [(1,1), (2,3), (3,2), (5,4), (8,5)]
    row, c, marks, affected = 1, 0, 0, 0
    for t in range(8193):
        if t <= 128 or t in (257, 4096, 8192):
            for w, h in (cases if t <= 128 else [cases[-1]]):
                for full in (False, True):
                    result, bit, calls = aggregate(t, w, h, full)
                    assert result == (c if full else c % (1 << t)), (t, w, h, full)
                    assert bit == (row >> t) & 1
            if t in (4, 8, 16, 32, 257, 4096, 8192):
                raw = c % (1 << t)
                assert undo(3**t-2*raw, t) == (row % (1 << (t+1)))
                print("n", t, "centre", bit, "marks", marks, "full tiles", calls,
                      "residue tiles", aggregate(t)[2],
                      "C", c if t<=32 else sha256(hex(c).encode()).hexdigest())
        if t < 8192:
            m = row & ~(row << 1) & (row << 2)
            if t < 4096:
                affected += (m % (1 << 4096)).bit_count()
            marks += m.bit_count()
            c = 3*c + weight(m)
            row ^= (row << 1) | (row << 2)
    print("n 4096 nonzero terms before combination at centre precision", affected)


if __name__ == "__main__":
    tiles()
    seeds()
