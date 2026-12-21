"""Exact first colour changes for arbitrary rows, checked by ordinary ticks."""

from pathlib import Path
import runpy

_helpers = runpy.run_path(str(Path(__file__).with_name("countdown.py")))
encode, tick = (_helpers[k] for k in ("encode", "tick"))


def delays(row):
    """On the occupied interval. The exterior needs only distance to the nearer edge."""
    ages = encode(row)
    wait = {j: e + 1 for j, e in ages.items()}
    previous = None
    for y in sorted(row):
        if previous is not None:
            x = previous
            w = y - x - 1
            for j in range(x + 1, y):
                wait[j] = min(j - x, y - j)
            if w % 2:
                m = w // 2
                e = ages[x]
                west = (0 if e else ages[x - 1] + 1) if m % 2 else e
                wait[x + m + 1] = m + west + 2
        previous = y
    return wait


def verify(row):
    w = delays(row)
    if not w:
        return
    assert set(w) == set(range(min(row), max(row) + 1))
    assert all(1 <= d <= j - min(row) + 2 for j, d in w.items())
    later = row
    for h in range(1, max(w.values()) + 1):
        later = tick(later)
        for j in (later ^ row) & w.keys():
            assert w.pop(j) == h
    assert not w


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for n in range(15):
        for k in range(1 << n):
            verify({i for i in range(n) if (k >> i) & 1})
    print("32767 padded parents, all first flips match")
    for n in range(0, 32, 2):
        assert all(d == j + 2 for j, d in delays(set(range(0, n + 1, 2))).items())
    row = {0}
    for t in range(513):
        verify(row)
        if t in (32, 96, 160, 224):
            d = delays(row)
            print(
                t, "east 18 bits", "".join("01"[j in row] for j in range(t - 17, t + 1))
            )
            print(t, "east 18 delays", [d[j] for j in range(t - 17, t + 1)])
        row = tick(row)
    print("All seed sites through tick 512 match")
