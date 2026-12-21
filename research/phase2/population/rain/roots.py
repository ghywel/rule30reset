"""Classify complete twin-free chains by the gap at the root's birth."""

from collections import Counter
from pathlib import Path
import runpy

step = runpy.run_path(str(Path(__file__).with_name("streaks.py")))["step"]


def roots(n):
    x = 1
    kinds = Counter()
    longest = {}
    checks = {}
    for t in range(1, n + 1):
        y = step(x)
        # Site indices in the new row are 0..2t. East is increasing.
        b = y & ~(x << 1)
        twins = b & (b >> 2) & ~(y >> 1)
        west = twins & (y << 1 | ~(y << 2))
        kinds["W twins"] += west.bit_count()
        # E of lifetime two. Parent right black, child immediately
        # west white, two west white. Its right neighbour survives.
        e = b & x & ~(y << 1) & ~(y << 2)
        assert not e & ~(y >> 1)
        d = 2
        left = e
        transfer = 0
        while left:
            group = left & (y >> d)
            left ^= group
            g = d - 2
            if g >= 2 and group:
                transfer |= group
                length = (g + 2) // 4
                if g % 4 == 3:
                    kinds["E then twins"] += group.bit_count()
                else:
                    kinds[length] += group.bit_count()
                    if length not in longest:
                        longest[length] = (t, (group & -group).bit_length() - 1 - t, g)
                # Check each predicted transfer and first twin directly.
                for a in range(1, length + 1):
                    tt = t + 2 * a - 1
                    flag = a == length and g % 4 == 3
                    old, yes = checks.get(tt, (0, 0))
                    at = group << (4 * a - 1)
                    assert not old & at
                    checks[tt] = (old | at, yes | (at if flag else 0))
            d += 1
            assert d <= 2 * t + 3
        v = step(y)
        assert transfer == e & ((v & ~(y << 1)) >> 3) & (v >> 1) & (y >> 1) & ~(v >> 2)
        if t in checks:
            at, yes = checks.pop(t)
            assert (at & twins) == yes
            assert not at & ~(b & (y << 2) & ~(y << 1))
        x = y
    for t in range(n + 1, max(checks, default=n) + 1):
        y = step(x)
        b = y & ~(x << 1)
        at, yes = checks.get(t, (0, 0))
        assert (at & b & (b >> 2) & ~(y >> 1)) == yes
        assert not at & ~(b & (y << 2) & ~(y << 1))
        x = y
    print("Roots born through", n, "with at least one link", sum(kinds.values()))
    with_twins = kinds["W twins"] + kinds["E then twins"]
    print(
        "including twins",
        with_twins,
        f"{with_twins / sum(kinds.values()):.9f}",
        "fair",
        f"{34 / 45:.9f}",
    )
    print("start with twins", kinds["W twins"], "later twins", kinds["E then twins"])
    print("twin-free chains by transfers, count, first (t,x,G)")
    for i in sorted(longest):
        print(i, kinds[i], longest[i])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    roots(16384)
