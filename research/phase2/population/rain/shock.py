"""One-seed growth data. All comparisons use the R323 exact census, no fitting."""

import runpy
from pathlib import Path

import numpy as np

_code = runpy.run_path(str(Path(__file__).with_name("streaks.py")))
load, step = _code["load"], _code["step"]
from sys import argv


def analyse(path):
    p, s, h, tw = load(path)
    p = np.r_[1, p]
    d = np.diff(p)
    t = np.arange(1, len(p))
    z = (d - 1) / np.sqrt(2 * t + 1)
    j = (t >= 1024) & (t < len(d))
    cases = []
    for name, which in [
        ("loss", d < 0),
        ("one", z <= -1),
        ("two", z <= -2),
        ("three", z <= -3),
        ("gain", d > 0),
        ("one+", z >= 1),
        ("two+", z >= 2),
        ("three+", z >= 3),
    ]:
        idx = t[which & j]
        f = d[idx] * np.sign(d[idx - 1])
        cases.append(
            (
                name,
                len(idx),
                np.count_nonzero(f < 0),
                np.mean(f < 0),
                np.mean(f <= -np.abs(d[idx - 1])),
            )
        )
    print(
        "ticks 1024..1048575. size = (change-1)/sqrt(width). rows direction_flips fraction complete_reversal_fraction"
    )
    for name, num, count, f, back in cases:
        print(name, num, count, f"{f:.7f}", f"{back:.7f}")
    # R_j(2^k) from one limited right-hand cone. Need only the first
    # 256 bits. Verify inferred rightmost deaths pointwise on the prefix.
    mask = (1 << 256) - 1
    x = 1
    spans = []
    print("power tick prev pop net next B D norm deaths_at_right")
    for r in range(1, len(d) + 1):
        y = (x ^ (x << 1 | x << 2)) & mask
        ends = (x ^ (x + 1)).bit_length() - 1
        gap = ((y >> 1) & -(y >> 1)).bit_length() - 1
        assert gap >= 0 and ends == gap + 1
        k = (r & -r).bit_length() - 1
        if r == 1 << k:
            spans.append(gap)
            print(
                k,
                r,
                p[r - 1],
                p[r],
                d[r - 1],
                d[r] if r < len(d) else "-",
                p[r] - s[r - 1],
                p[r - 1] - s[r - 1],
                f"{z[r - 1]:.5f}",
                gap,
            )
        assert gap == spans[k]
        x = y
    print("prefix ruler", *spans)
    print(
        "ticks 28..36. rightmost r, gap before edge, death run coordinates and tip fate"
    )
    x = 1
    for r in range(1, 37):
        y = step(x)
        if r >= 28:
            f = (x << 1) & ~y
            chunks = []
            while f:
                i = (f & -f).bit_length() - 1
                v = f >> i
                size = (v ^ (v + 1)).bit_length() - 1
                w = size + int(not ((y >> (i + size)) & 1))
                assert y >> (i + w) & 1
                kind = "direct" if w == 1 else "BB" if w % 2 == 0 else "twin"
                chunks.append(f"{i - r}..{i + size - 1 - r}/{w}/{kind}@{r + w // 2}")
                f ^= ((1 << size) - 1) << i
            print(
                r,
                len(bin(x)[2:].split("0")[-1]),
                spans[(r & -r).bit_length() - 1],
                *chunks,
            )
        x = y


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    analyse(argv[1])
