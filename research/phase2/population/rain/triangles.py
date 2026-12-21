"""Check the birth and 101 schedules launched by every run of deaths."""

import runpy
from collections import Counter
from pathlib import Path
from sys import argv

_code = runpy.run_path(str(Path(__file__).with_name("streaks.py")))
load, step, stars = (_code[k] for k in ("load", "step", "stars"))


def verify(data, n=16384):
    due, doubles, twins = Counter(), Counter(), Counter()
    dest = Counter()
    lengths = Counter()
    launched = predicted = born = lost = direct = 0
    x = 1
    for t in range(1, n + 1):
        y = step(x)
        d = (x << 1) & ~y
        b = y & ~(x << 1)
        inner = b & ~(1 | (1 << (2 * t)))
        assert due.pop(t, 0) == inner
        assert doubles.pop(t, 0) == b & (b << 1)
        assert twins.pop(t, 0) == b & (b << 2) & ~(y << 1)
        born += inner.bit_count()
        # A lost 101 has a white centre for one more date. It is born on the next.
        c = (stars(x) << 1) & ~stars(y)
        assert (step(y) & c) == c and ((y << 1) & c) == 0
        lost += c.bit_count()
        leaders = d & ~(d << 1)
        w = 0
        new = 0
        while leaders:
            w += 1
            mask = leaders & (y >> w)
            leaders ^= mask
            if not mask:
                continue
            add = (mask & ~(d >> (w - 1))).bit_count()
            assert add == (mask & (c >> w)).bit_count()
            if w > 1:
                assert not mask & ~(d >> (w - 2))
            count = mask.bit_count()
            launched += count
            lengths[w] += count
            dest[w, False] += count - add
            dest[w, True] += add
            m = w // 2
            if w == 1:
                direct += count
                new |= mask << 1
            else:
                tip = twins if w % 2 else doubles
                assert not tip[t + m] & (mask << w)
                tip[t + m] |= mask << w
            for a in range(1, m + 1):
                hits = (mask << (2 * a - 1)) | (mask << w)
                assert not due[t + a] & hits and hits.bit_count() == 2 * count
                due[t + a] |= hits
                predicted += 2 * count
        assert new == b & (d << 1) & ((y & ~b) << 2)
        x = y
    pending = sum(q.bit_count() for q in due.values())
    print(
        "through",
        n,
        "bursts",
        launched,
        "lost 101s",
        lost,
        "maximum width",
        max(lengths),
    )
    print("interior births", born, "all predicted", predicted, "after cutoff", pending)
    assert born == predicted - pending and launched == sum(lengths.values())
    assert sum(v for (w, c), v in dest.items() if c) == lost
    print("tip fate: direct, double, twin (including future tips)")
    print(
        direct,
        sum(v for w, v in lengths.items() if w % 2 == 0),
        sum(v for w, v in lengths.items() if w > 1 and w % 2),
    )
    print("width without_extra_white with_extra_white")
    for w in sorted(lengths):
        print(w, dest[w, False], dest[w, True])
    # Follow only the outstanding forecasts beyond the cutoff.
    final = max(due)
    for t in range(n + 1, final + 1):
        y = step(x)
        b = y & ~(x << 1)
        assert not due[t] & ~b
        assert not doubles[t] & ~(b & (b << 1))
        assert not twins[t] & ~(b & (b << 2) & ~(y << 1))
        x = y
    print("forecasts verified through", final)
    assert born == int((data[0][:n] - data[1][:n] - 2).sum())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    verify(load(argv[1]))
