"""Comparing the two readings. Python 3.10 or newer, assertions enabled."""
from itertools import product


def step(x):
    return x ^ ((x << 1) | (x << 2))


def masks(x):
    """Left end of parent triple has the same index as the child in its new width."""
    full = (1 << (x.bit_length() + 2)) - 1
    return full ^ (x | (x << 1) | (x << 2)), x & ~(x << 1) & (x << 2)


def observed(x, y):
    return ((1 << (x.bit_length() + 2)) - 1) ^ (y | (x << 1))


def value(x):
    """Convert the 0/1 bits of x into the integer with the same digits in base -2."""
    even = ((1 << (2 * ((x.bit_length() + 1) // 2))) - 1) // 3
    return (x & even) - (x & ~even)


def equations(x, y, u, h):
    assert x & 1 and y & 1 and y.bit_length() == x.bit_length() + 2
    assert not (u & h) and (u | h) == observed(x, y)
    assert value(y) == 3*value(x) - 2*value(h)
    assert 2*y.bit_count()+3*x.bit_count()+3*u.bit_count()+h.bit_count() == 3*y.bit_length()


def polynomial_check():
    for n in range(1, 10):
        for x in range(1 << (n-1), 1 << n):
            if not x & 1:
                continue
            y = step(x)
            u, h = masks(x)
            equations(x, y, u, h)
            assert observed(x, y) == u | h
            for z in range(-3, 5):
                def val(w):
                    return sum(z**j for j in range(n+2) if (w >> j) & 1)
                L = 1 + z + z*z
                P = val((1 << (n+2)) - 1)
                assert (1+z)*val(y) == (2+z)*(P-val(u))-L*val(x)-z*val(h)


def local_check():
    # At a first mistake, position j is a genuine empty event.
    # Requiring the same E rejects a false positive immediately at j+1.
    for c in (0, 1):
        carry = -1  # 000 wrongly called 101
        assert (3*c-carry) % 2 != c
    # From the first missed 101 to rejoining the ordinary carry.
    paths = set()

    def extend(a, b, carry, path, diffs):
        if path and carry == b-a+a*b:
            paths.add((path, diffs))
            return
        assert len(path) < 4
        for c in (0, 1):
            y = (3*c-carry) % 2
            e = int(not (y | b))
            real_y = c ^ (a | b)
            real_e = int(not (real_y | b))
            real_h = a*(1-b)*c
            for mark in (0, 1):
                if mark > e or mark > c:
                    continue
                if not path and (not real_h or mark):
                    continue
                diff = (y-real_y, e-real_e, mark-real_h)
                extend(b, c, (3*c-carry)//2-mark, path+str(c),
                       tuple(p+q for p, q in zip(diffs, diff)))
    extend(1, 0, -1, '', (0, 0, 0))
    assert paths == {('10', (-1, 0, -1)), ('111', (2, 0, -1)),
                     ('1100', (-1, 1, -1)), ('1101', (1, -1, -2))}
    print('after 101, changes in B E H, residual')
    for path, (d, e, h) in sorted(paths):
        print(path[1:], d, e, h, 2*d+3*e-2*h)


def changes(y, z, k):
    for _ in range(k):
        yield z.bit_count()-y.bit_count()
        y, z = step(y), step(z)


def one_deletion_limit():
    for k in range(1, 5):
        # The original parent bits within radius 2k-1 suffice. Add one guard per side.
        j = 2*k
        sums = set()
        for a, b in product(range(1 << (j-1)), range(1 << (j-2))):
            x = (a << (j+2)) | (5 << (j-2)) | b
            y = step(x)
            sums.add(sum(changes(y, y ^ (1 << (j+1)), k)))
        assert (2 in sums) == (k == 4)
        print('one omission', k, 'affected rows, possible net changes', sorted(sums))


def seed():
    x, lead = 1, 0
    for t in range(49166):
        lead += 2*x.bit_count() - (2*t+1)
        assert lead != 0
        if t < 49165:
            x = step(x)
    assert x.bit_length() == 2*49165+1
    u, h = masks(x)
    y = step(x)
    equations(x, y, u, h)

    # For each 0101, test a window containing all information needed for the change.
    m = h & ~(x >> 1)
    n, hits = m.bit_count(), []
    while m:
        bit = m & -m
        m ^= bit
        j = bit.bit_length()-1
        lo = max(0, j-8)
        w = (y >> lo) & ((1 << (j+10-lo))-1)
        if sum(changes(w, w ^ (1 << (j+1-lo)), 4)) == 2:
            hits.append(j)
    assert (n, len(hits), hits[0]) == (6158, 626, 400)
    print('eligible', n, 'ties', len(hits), 'first', hits[0])

    # A. Keep every empty mark but mislabel exactly one 101 as 000.
    j = 400
    g = y ^ (1 << (j+1))
    assert (x >> (j-2)) & 15 == 5
    assert observed(x, y) == observed(x, g)
    equations(x, g, u | (1 << j), h ^ (1 << j))

    # B. Keep both counts, but supply the two typed maps of a different parent.
    j = 1037
    alt = x ^ (0b110010100 << (j-4))
    assert alt.bit_length() == x.bit_length() and alt.bit_count() == x.bit_count()
    uu, hh = masks(alt)
    assert u ^ uu == 17 << j and h ^ hh == 9 << j
    assert (uu.bit_count(), hh.bit_count()) == (u.bit_count(), h.bit_count())
    z = y ^ (15 << (j+1))
    assert observed(x, z) == observed(alt, step(alt)) != observed(x, y)
    assert z != step(alt)
    assert (h >> j) & 1 and (u >> (j+4)) & 1 and (hh >> (j+3)) & 1
    equations(x, z, uu, hh)
    for v in x, alt, y, z:
        print(format((v >> (j-6)) & 8191, '013b'))

    # From that step onward every displayed history uses the genuine local rule.
    for name, r, target in (('real', y, [0, 0, 0, 0]), ('A', g, [-1, 1, -1, 3]),
                            ('B', z, [0, 0, 0, 2])):
        assert list(changes(y, r, 4)) == target
        d = lead
        for tick in range(49166, 49170):
            assert r.bit_length() == 2*tick+1
            d += 2*r.bit_count() - (2*tick+1)
            assert tick == 49169 or d != 0
            equations(r, step(r), *masks(r))
            r = step(r)
        assert d == (-4 if name == 'real' else 0)
        print(name, target, 'final D', d)


if __name__ == '__main__':
    polynomial_check()
    local_check()
    one_deletion_limit()
    seed()
