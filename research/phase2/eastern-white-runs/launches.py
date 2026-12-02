"""Check the two one-row launch certificates against actual singleton time traces."""
import json
from itertools import pairwise


LIMIT = 1 << 17
MAX_WIDTH = 24


def main():
    # Bit t+i denotes column i on the row of age t.
    row = 1
    windows = []
    for t in range(LIMIT + MAX_WIDTH + 10):
        offset = t - MAX_WIDTH
        window = row >> offset if offset >= 0 else row << -offset
        windows.append(window & ((1 << (MAX_WIDTH + 2)) - 1))
        row = (row << 2) ^ ((row << 1) | row)

    def bit(t, i):
        return (windows[t] >> (MAX_WIDTH + i)) & 1

    # Scalar light cone checks orientation, outside cells and the packed update.
    live = {0}
    for t in range(65):
        assert all(bit(t, i) == (i in live) for i in range(-MAX_WIDTH, 2))
        live = {i for i in range(-t-1, t+2)
                if ((i-1 in live) ^ ((i in live) or (i+1 in live)))}

    black = [0] * (len(windows) + 1)
    for t in reversed(range(len(windows))):
        if bit(t, 0):
            black[t] = 1 + black[t+1]

    events = [[], []]
    for a in range(1, LIMIT):
        t = a - 1
        b = bit(t, 1)
        read = [bit(t, -k) for k in range(4)]
        width = 0
        if read == [0, 1-b, 1-b, b]:
            for k in range(4, MAX_WIDTH+1):
                if bit(t, -k) != (k % 2 == 0):
                    break
                width = k
        actual = black[a] if not bit(t, 0) else 0
        assert a + actual < len(windows)
        assert width == (min(actual, MAX_WIDTH) if actual >= 4 else 0), (a, width, actual)
        if width >= 4:
            events[b].append((a, actual))
        if width >= 9:
            assert all(not bit(a+u, 1) for u in range(9, actual+1))

    shells = {}
    for e in range(12, 17):
        shells[e] = [[sum(2**e <= a < 2**(e+1) and length >= k for a, length in branch)
                      for branch in events] for k in (8, 12)]
    returns = {}
    for b, branch in enumerate(events):
        visits = [(a, n) for a, n in branch if n >= 8]
        attempts = []
        for (a, n), ((c, nc), (d, nd)) in zip(visits, pairwise(visits[1:])):
            if n == 8:
                attempts.append((a, c, nc, d, nd))
        misses = [v for v in attempts if max(v[2], v[4]) == 8]
        returns[b] = dict(complete_attempts=len(attempts), misses=len(misses),
                          first_miss=next(iter(misses), None))
    best = []
    for branch in events:
        a, n = max(branch, key=lambda item: item[1])
        best.append(dict(start=a, black_ticks=n, forced_east=[a+9, a+n]))
    print(json.dumps(dict(onsets=[1, LIMIT-1], tested_widths=[4, MAX_WIDTH],
                          shells_by_width_8_12_then_tip_0_1=shells, two_returns=returns,
                          best_by_tip=best), indent=2))


if __name__ == "__main__":
    main()
