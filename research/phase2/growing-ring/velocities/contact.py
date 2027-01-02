"""R560. Compare a line and a closed ring. Independently check the local collision test."""

from itertools import accumulate, product

from decode import START, W

DS = (-1, 0, -1, -1, 0, 0, -1, -1, 1, -1, 1, -1, 1)
INC = [0] + list(accumulate(1 - d for d in DS))


def w(i):
    return W[i % 31]


def contact(m):
    if m == 1:
        return 29
    z, r = divmod(31 * m - 56, 17)
    j = next(i for i, a in enumerate(INC) if a > r)
    return 57 + 13 * z + j


def error_time(m):
    return contact(m) + 1 + 2 * (m % 34 in (6, 33))


def phase(r):
    return (2 + 17 * r + sum(DS[:r])) % 31


def words():
    # Same twelve-bit front as R555. Each successor is checked for all
    # possible continuations, including ones the true orbit may never take.
    seen = [(0, START, False)]
    heads = [set() for _ in DS]
    for r, x, returned in seen:
        p = phase(r)
        if returned:
            heads[r].add("".join(str(int(c != w(p + j))) for j, c in enumerate(x[:4])))
        k = DS[r] + 1
        for tail in ("00", "01", "10", "11"):
            z = w(p - 2) + w(p - 1) + x + tail
            y = "".join(
                str(int(a) ^ int(max(b, c))) for a, b, c in zip(z, z[1:], z[2:])
            )
            assert all(y[i] == w(p + 16 + i) for i in range(k))
            assert y[k] != w(p + 16 + k)
            state = ((r + 1) % 13, y[k : k + 12], returned or r == 12)
            if state not in seen:
                seen.append(state)
    assert len({(r, x) for r, x, _ in seen}) == 50 and all(len(A) == 1 for A in heads)
    return [tuple(map(int, next(iter(A)))) for A in heads]


def right(t):
    return sum(w(23 + 18 * i) == "0" for i in range(t % 62)) % 2


def clash(L, R, e):
    return any(
        (R[j] & L[e - j]) ^ (R[j - 1] & L[e - j - 1] if 0 < j < e else 0)
        for j in range(e + 1)
    )


def validate():
    heads = words()
    print(
        "First four discrepancy bits by cycle phase:",
        " ".join("".join(map(str, v)) for v in heads),
    )
    # All subsequent arrivals have the same data, after m += 34, t += 806.
    late = []
    for m in range(2, 36):
        t = contact(m)
        assert contact(m + 34) == t + 806
        z, r = divmod(t - 57, 13)
        e = 55 + 17 * z + INC[r] - 31 * m
        assert e in (0, 1)
        for i in range(3):
            assert 0 <= e <= 3
            outcomes = {
                clash(heads[r], (1, right(t + i), a, b), e)
                for a, b in product((0, 1), repeat=2)
            }
            assert len(outcomes) == 1
            if True in outcomes:
                break
            e += 1 - DS[r]
            r = (r + 1) % 13
        else:
            raise AssertionError(m)
        if i:
            late.append(m)
        assert t + i + 1 == error_time(m)
    print("Delayed classes modulo 34:", late)


def tick(x):
    return x ^ ((x >> 1) | (x >> 2))


def ring(x, n):
    return tick(x << 1 | x >> (n - 1) | (x & 1) << (n + 1)) & ((1 << n) - 1)


def direct(m, stop):
    """No front formulas. Five copies cover stop <= n. The common
    right-hand padding is arbitrary. The active line window shifts at every tick.
    """
    n = 31 * m
    assert stop <= n
    rot = W[22:] + W[:22]
    ref = int((rot * m)[::-1], 2)
    bg = ref | ref << n | ref << (2 * n) | ref << (3 * n) | ref << (4 * n)
    x = bg ^ (1 << (2 * n))
    a = ref ^ 1
    mask = (1 << n) - 1
    b = None
    for t in range(stop + 1):
        d = bg ^ x
        assert d.bit_length() == 2 * n + 1
        span = d.bit_length() - ((d & -d).bit_length() - 1)
        if b is None and span >= n:
            b = (t, span)
        g = d << (t % n)
        z = ref
        while g:
            z ^= g & mask
            g >>= n
        if a != z:
            return b, t, (a ^ z).bit_count()
        bg = tick(bg)
        x = tick(x)
        ref = ring(ref, n)
        a = ring(a, n)
    raise ValueError("no mismatch")


if __name__ == "__main__":
    validate()
    for m in range(1, 103):
        t = contact(m)
        (found, span), first, changes = direct(m, error_time(m))
        assert (found, first) == (t, error_time(m))
        if m in (1, 2, 3, 6, 16, 23, 33, 102):
            print(
                f"m={m}  N={31 * m}  contact={found}  span={span}  error={first}  wrong cells={changes}"
            )
    print("All 102 direct comparisons passed.")
