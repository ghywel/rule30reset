"""Finite witnesses for all h-step countdown dependencies.

Only ordinary Rule 30 generates output rows. Read the future countdown
by waiting for white. Test both extremes, every interior position and
the two possible replacements of the western extreme.
"""

from functools import lru_cache
from hashlib import sha256
from itertools import product


def advance(x):
    # Bit indices increase to the east. Add one white pad site per side.
    return (x << 2) ^ ((x << 1) | x)


def future(sites, h, j):
    lo = min(sites | {j})
    x = sum(1 << (s - lo) for s in sites)
    for _ in range(h):
        x = advance(x)
    k = j - lo + h
    a = -1
    while (x >> k) & 1:
        a += 1
        x = advance(x)
        k += 1
    return a  # white = -1


def label(sites, j):
    if j not in sites:
        return -1
    n = 0
    while (j - n in sites) != (j - n - 1 in sites):
        n += 1
    return n


def changes(x, y, cap=None):
    def f(a):
        return a if cap is None else min(cap, a)

    return {i for i in x | y if f(label(x, i)) != f(label(y, i))}


@lru_cache(None)
def lock(k):
    """A finite parent for k consecutive four-site advances from site 0."""
    if k == 1:
        return tuple(map(int, "1100011110"))
    y = lock(k - 1)
    x = [1, 1, 0, 0, 0] + [0] * len(y)
    for i in range(len(y) - 1, 1, -1):
        x[i + 3] = y[i] ^ (x[i + 4] | x[i + 5])
    assert x[5] == 1
    return tuple(x)


def outside(h, d):
    """h < d < 4h. One initial colour changes, at 0."""
    c = 2 + d % 2
    q = 1 + (d - c + 3) // 4
    # Lift once more, then erase all sites west of the intended E birth.
    x = {c - 4 + i for i, b in enumerate(lock(q + 1)) if b and i >= 5}
    y = x | {0}
    assert {future(z, 1, c) for z in [x, y]} == {c - 2, 1 if c == 2 else 2}
    a, b = sorted(future(z, q, d) for z in [x, y])
    assert a == d - q - 1 and b == a + 1 and q <= h
    return x, y


def inside(h, d):
    """-h <= d <= h. Find an isolated input label change at 0."""
    m = h + d
    if m in [0, 1, 4, 2 * h]:
        s = set()
    elif m == 2:
        s = {-2, -1} if h == 2 else {-3, -2}
    else:
        s = {m - 3, m - 2} if m % 4 == 0 else set()
        # Changing site m has different output derivatives for the two
        # choices at site 0. At least one choice at m therefore works.
        ways = []
        for end in [set(), {m}]:
            ways.append(tuple(future(s | end | z, h, d) >= 0 for z in [set(), {0}]))
        assert sum(map(sum, ways)) % 2 == 1
        if ways[0][0] == ways[0][1]:
            s.add(m)
    return s, s | {0}


def check(H):
    digest = sha256()
    n = 0
    for h in range(1, H + 1):
        for d in range(-h, 4 * h):
            x, y = (inside if d <= h else outside)(h, d)
            assert changes(x, y) == {0}
            a, b = sorted(future(z, h, d) for z in [x, y])
            if (h, d) == (2, 0):
                assert a == 0 and b >= 1
            elif d <= h:
                assert a == -1 and b >= 0
            else:
                assert a == d - h - 1 and b == a + 1
            digest.update(repr((h, d, sorted(x), sorted(y), a, b)).encode())
            n += 1
        p = {i for i, b in enumerate(lock(h)[: 5 * h + 1]) if b}
        # Changing -1, or -2 under a white -1, changes only that label and 0.
        for i, a in [(-1, 0), (-2, 3)]:
            x = p | {i}
            assert changes(p, x) == {i, 0}
            assert future(p, h, 4 * h) == 3 * h + 1
            assert future(x, h, 4 * h) == 3 * h + a
            digest.update(repr((h, i, sorted(x), a)).encode())
            n += 1
    print("horizons 1 through", H, "witness pairs", n)
    print("witness SHA-256", digest.hexdigest())


def centre_exception():
    x, y = {2}, {0, 2}
    assert changes(x, y, 1) == {0}
    assert (future(x, 2, 0) >= 0) != (future(y, 2, 0) >= 0)
    # For the other direction the 5-bit raw cone gives every possibility.
    seen = {}
    for bits in product([0, 1], repeat=5):
        x = {i - 2 for i, b in enumerate(bits) if b}
        key = tuple(min(label(x, j), 2) for j in (1, 2)) + bits[:2]
        z = future(x, 2, 0) >= 0
        assert seen.setdefault(key, z) == z
    print(
        "two-step colour, centre omitted, all 32 raw words agree on", len(seen), "keys"
    )


def cover_check():
    """All subsets of western depths 0..T, all raw words of needed width."""
    tests = words = 0
    for h, t, lim in product([1, 2], range(4), range(4)):
        cap = 3 * h + t
        # Bit 0 is p-T-L. This is enough even for the westernmost label.
        p = t + lim
        n = p + 5 * h + 1
        out = p + 5 * h
        truth = {}
        for x in range(1 << n):
            z = x
            for _ in range(h):
                z = advance(z)
            b = -1
            if z >> out & 1:
                b = 0
                while b < cap and ((z >> (out - b)) ^ (z >> (out - b - 1))) & 1:
                    b += 1
            a = prev = labels = 0
            for i in range(n):
                c = (x >> i) & 1
                a = min(a + 1, lim) if prev != c else 0
                if i >= lim and c:
                    labels |= (a + 1) << (3 * (i - lim))
                prev = c
            assert truth.setdefault(labels, b) == b
            words += 1
        for mask in range(1 << (t + 1)):
            chosen = {k for k in range(t + 1) if mask >> k & 1}
            predicted = (lim >= 2 or 0 in chosen) and all(
                d in chosen or any(k % 2 == 0 and 0 < d - k <= lim for k in chosen)
                for d in range(1, t + 1)
            )
            keep = ~sum(7 << (3 * (t - k)) for k in range(t + 1) if k not in chosen)
            seen = {}
            works = all(seen.setdefault(x & keep, b) == b for x, b in truth.items())
            assert works == predicted, (h, t, lim, chosen)
            tests += 1
    print("h 1,2 and T,L 0..3:", tests, "western sets,", words, "raw rows")


if __name__ == "__main__":
    check(64)
    centre_exception()
    cover_check()
    for h in (1, 2, 3, 4, 16, 64):
        # Strip the last 4 unused eastern sites at the back end of the cone.
        w = "".join(map(str, lock(h)[: 5 * h + 1]))
        print(
            "h",
            h,
            "prefix",
            w if h <= 4 else w[:26] + "...",
            "outputs at",
            4 * h,
            "for A(0) of 0,1,3:",
            3 * h,
            3 * h + 1,
            3 * h + 3,
        )
