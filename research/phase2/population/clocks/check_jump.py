"""Independent test against the original neighbourhood table."""

import runpy
from collections import Counter
from pathlib import Path
from random import Random

u = runpy.run_path(str(Path(__file__).with_name("jump.py")))
Record, read, west = (u[k] for k in ("Record", "read", "west"))


def evolve(x):
    return {
        j
        for j in range(min(x) - 1, max(x) + 2)
        if (30 >> (4 * (j - 1 in x) + 2 * (j in x) + (j + 1 in x))) & 1
    }


def check(x, h):
    r = Record.from_row(x)
    y = x
    for i in range(r.L):
        assert (0 in y) == r.black
        y = evolve(y)
    assert (0 in y) != r.black
    at_flip = y
    a, b = read(y, -1, -1, h), read(y, 1, 1, h)
    assert r.left(x, h) == a, (r, x, a, r.left(x, h))
    assert west(a, h, r.L, r.mode, True) == read(x, -r.L - 1, -1, h)
    assert r.right(x, h) == b, (r, x, b, r.right(x, h))
    q = None
    out = 0
    for i in range(1, h + 1):
        y = evolve(y)
        out |= (0 in y) << (i - 1)
        if q is None and (0 in y) == r.black:
            q = i
    assert r.post(x, h) == out, (r, x, out)
    assert r.one(x) == out & 1, (r, x)
    assert r.following(x, h) == q, (r, x, q, r.following(x, h))
    assert r.next_wait(x) == Record.from_row(at_flip).L
    return r.mode


def synthetic(L, h, mode, R):
    # Construct exactly the prescribed first run. Add h fresh western bits.
    if mode == -1:
        a = set(range(0, -L, -2))
        if L % 2:
            a.add(-L)
        a |= {j for j in range(1, L + h + 1) if R.getrandbits(1)}
    elif mode == 0:
        a = {-L, L + 1}
    elif mode == 1:
        a = {L}
    else:
        # For even m, A(-m-1) = d-2. For odd m and d=2 use A>=1.
        # For odd m and d>=3 use A=0 and A(-m-2)=d-3.
        d = 2 if mode == 2 else R.randrange(3, L + 1)
        m = L - d
        j = -m - 1
        a = {-j, j}
        if m % 2 and d == 2:
            pass
        else:
            if m % 2 and d >= 3:
                j -= 1
            # impose alternating run from j left with break at -L
            a.update(range(j, -L, -2))
            if j == -L or (j + L) % 2:
                a.add(-L)
    a |= {j for j in range(-L - h, -L) if R.getrandbits(1)}
    if mode >= 0:
        a |= {j for j in range(max(a) + 1, L + h + 1) if R.getrandbits(1)}
    return a


def main():
    c = Counter()
    for w in range(15):
        for k in range(1 << w):
            if k == 0:
                try:
                    Record.from_row(set())
                except ValueError:
                    continue
                raise AssertionError("Empty rows never flip")
            x = {i - w // 2 for i in range(w) if k >> i & 1}
            c[check(x, 6)] += 1
    print(
        "32767 padded words at h=6, including 15 empty words with no events",
        sorted(c.items()),
    )
    r = Random(33031)
    for L in [
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        10,
        11,
        15,
        16,
        17,
        23,
        32,
        33,
        63,
        65,
        126,
        127,
        128,
        129,
        193,
        256,
    ]:
        for mode in range(-1, 4):
            x = synthetic(L, 12, mode, r)
            assert Record.from_row(x).L == L, (L, mode, x, Record.from_row(x))
            assert check(x, 12) == mode
            for h in range(1, 13):
                assert Record.from_row(x).post(x, 12) % (1 << h) == Record.from_row(
                    x
                ).post(x, h)
    print("Five modes at 23 lengths to 256 agree through h=12")
    for _ in range(500):
        w = r.randrange(2, 192)
        x = {i - w // 2 for i in range(w) if r.getrandbits(1)}
        check(x | {w}, r.randrange(1, 18))
    print("500 random finite words through h=17")
    for h in range(1, 9):
        for mode in range(-1, 4):
            for L in (9, 38, 10**12 + 17):
                series = {west(x, h, L, mode) for x in range(1 << h)}
                assert len(series) == 1 << h
                assert all(
                    west(west(x, h, L, mode), h, L, mode, True) == x for x in series
                )
    print("All 5 western permutations checked at h=1..8 for L=9,38,1000000000017")
    for mode in range(-1, 4):
        L = 10**12 + 17
        d = max(mode, 0)
        rec = Record(mode == -1, L, d)
        x = {-L - 1, -L - 5, -L - 6, L - d + 1, L - d + 4}
        print("formal strip only", mode, format(rec.post(x, 8), "08b")[::-1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
