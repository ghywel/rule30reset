"""Every bit is a fixed physical site. Packed bit zero moves one site west per row."""

from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from sys import argv

import numpy as np


def load(path):
    buf = Path(path).read_bytes()
    assert (
        sha256(buf).hexdigest()
        == "03450dd4ea230197afe1c80dc1f01264cf173a815c820dd3761e7b7fcd4f0e46"
    )
    return np.frombuffer(buf, "<u4").reshape(-1, 4).astype("i8").T


def step(x):
    return (x << 2) ^ ((x << 1) | x)


def at(z, t):
    return (z & -z).bit_length() - 1 - t


def stars(x):
    return x & (x << 2) & ~(x << 1)


def run(data, n=16384):
    p, s, h, twin = data
    names = ["BB west", "BB east", "twin west", "twin east", "single 100", "single 001"]
    life = [Counter() for _ in names]
    examples = {}
    maxes = {}
    groups = defaultdict(Counter)
    starts = Counter()
    ancestry = [1]
    a = 1
    for t in range(1, n + 1):
        y = step(a)
        z = step(y)
        b, l, d = y & ~(a << 1), y & (a << 1), (a << 1) & ~y
        assert (y.bit_count(), l.bit_count(), stars(a).bit_count()) == (
            p[t - 1],
            s[t - 1],
            h[t - 1],
        )
        b2 = z & ~(y << 1)
        d2 = (y << 1) & ~z
        # H measured at eastern endpoint. C measured at same site in child coordinates.
        hy = stars(y)
        c = (stars(a) << 1) & ~hy
        assert c == ((a << 4) & (stars(a) << 1))
        j0 = b & (y << 1)
        j2 = b & hy
        j1 = b & ~(j0 | j2)
        assert not (l & (l << 1)) and not (b & (b << 1) & (b << 2))
        assert d2.bit_count() == b.bit_count() // 2 + j0.bit_count()
        assert b2.bit_count() == 2 * (c.bit_count() + j1.bit_count())
        assert hy.bit_count() == h[t - 1] - c.bit_count() + j2.bit_count()
        # Two opposing births at distances 1 (double) or 2 (twin).
        bb = b & (b << 1)
        tw = b & (b << 2) & ~(y << 1)
        trans = b & (l << 2) & (d << 1)
        assert tw.bit_count() == twin[t - 1] and (tw | trans) == j2
        assert not (bb & ~(l >> 1)) and not (((bb | bb << 1) << 1) & ~d2)
        plain = b & ~(bb | (bb >> 1) | tw | (tw >> 2))
        parts = [bb >> 1, bb, tw >> 2, tw, plain & (a << 2), plain & a]
        assert sum(i.bit_count() for i in parts) == b.bit_count()
        assert (tw | trans) == hy & ~(stars(a) << 1)
        starts["twin"] += tw.bit_count()
        starts["transfer"] += trans.bit_count()
        starts["both at once"] += (tw & (trans << 2)).bit_count()
        if t == 32:
            print(
                "tick32 B L D Hparent Hchild J0 J1 J2+ lost",
                *(v.bit_count() for v in [b, l, d, stars(a), hy, j0, j1, j2, c]),
            )
        # Pass along the number of twin links on the same precursor chain,
        # including a same-tick twin that follows a transfer.
        layer = [(v << 1) & l for v in ancestry]
        for i, v in enumerate(layer):
            layer[i] |= (v << 2) & trans
        layer[0] |= b & ~hy
        layer.append(0)
        for i in range(len(layer) - 1):
            layer[i + 1] |= (layer[i] << 2) & tw
        while not layer[-1]:
            layer.pop()
        assert sum(layer) == y and sum(v.bit_count() for v in layer) == y.bit_count()
        assert not (layer[0] & hy & (hy << 2))
        ancestry = layer
        # Directly follow each newborn until death by iterating complete rows.
        rem = b
        extra = 0
        later = y
        while rem:
            later = step(later)
            dead = rem & ~(later >> (extra + 1))
            if dead:
                for i, v in enumerate(parts):
                    mask = v & dead
                    if mask:
                        life[i][extra] += mask.bit_count()
                        if i not in maxes or extra > maxes[i][0]:
                            maxes[i] = (extra, t, at(mask, t))
                        if extra >= 2:
                            examples.setdefault(names[i], (t, at(mask, t), extra))
                for k, v in enumerate(ancestry):
                    if v & dead:
                        assert extra <= 3 * k + 2, (t, k, extra)
                        groups[k][extra] += (v & dead).bit_count()
                if t == 32:
                    print(
                        "tick32 extra",
                        extra,
                        "sites",
                        [j for j in range(-t, t + 1) if (dead >> (j + t)) & 1],
                    )
                if extra == 1:
                    assert dead & 1 and bool(dead >> (2 * t)) == (t % 2 == 0)
                if extra == 0:
                    assert bool(dead >> (2 * t)) == (t % 2 == 1)
            rem ^= dead
            extra += 1
        assert t % 2 == 0 or (j0 >> (2 * t))
        assert t % 2 or (j1 >> (2 * t))
        assert j1 & 1
        a = y
    print("new 101s", dict(starts))
    print("category: total, extra 0,1,2+, mean extra, longest (extra,t,site)")
    for i, g in enumerate(life):
        m = sum(g.values())
        print(
            names[i],
            m,
            g[0],
            g[1],
            m - g[0] - g[1],
            f"{sum(k * v for k, v in g.items()) / m:.7f}",
            maxes[i],
        )
    print("first long life by kind (birth,site,extra)", examples)
    print("ancestral twin links, births, longest extra, ceiling, on ceiling")
    for k, g in sorted(groups.items()):
        print(k, sum(g.values()), max(g), 3 * k + 2, g[3 * k + 2])
    assert (
        sum(sum(g.values()) for g in life)
        == sum(sum(g.values()) for g in groups.values())
        == 67112798
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    run(load(argv[1]))
