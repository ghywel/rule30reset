"""Exact eastern stopping-distance counts for fully internal windows."""

from collections import Counter


def check(n=16384):
    total, unknown, first = Counter(), Counter(), {}
    ranges = []
    rows = []
    x = 1
    for t in range(n + 1):
        rows.append(x)
        y = (x << 2) ^ ((x << 1) | x)
        flips = (x << 1) ^ y
        undecided = (1 << (2 * t + 1)) - 1
        values = 0
        for k in range(1, t + 1):
            # All queries and all eastern sites through j+2k inside the old footprint.
            inside = (1 << (2 * t + 1 - 2 * k)) - 1
            values ^= (flips >> (2 * k)) & undecided & inside
            hits = undecided & (flips >> (2 * k + 1)) & inside
            assert (x ^ values) & hits == 0
            undecided = (undecided & inside) ^ hits
            unknown[k] += undecided.bit_count()
            if k == 22:
                u = undecided
                while u:
                    v = u & -u
                    ranges.append((t, v.bit_length() - 1))
                    u ^= v
            if not undecided:
                break
            if k not in first:
                first[k] = (t, (undecided & -undecided).bit_length() - 1 - t)
        x = y
    print(
        "Seed t=0 through",
        n,
        "fully internal sites, k pairs, unresolved count, fraction, independent fair fraction",
    )
    for k in sorted(unknown):
        total[k] = (n + 1 - k) ** 2
        print(k, unknown[k], f"{unknown[k] / total[k]:.10f}", f"{2 ** (-k):.10f}")
    print("longest internal ambiguous sample", max(first), first[max(first)])

    w = Counter(j for t, j in ranges)
    e = Counter(2 * t - j for t, j in ranges)
    print(
        "22 pairs, top western depths",
        w.most_common(2),
        "top eastern depths",
        e.most_common(2),
    )
    for j, start in [(112, 197), (120, 209)]:
        assert [t for t, r in ranges if r == j] == list(range(start, n + 1, 8))
        # depth 46 tests for a reset. The next row needs depth 47.
        top = j + 47
        mask = (1 << (top + 1)) - 1
        assert not (rows[start + 8] ^ rows[start + 16]) & mask
        for t in (start, start + 8):
            f = (rows[t] << 1) ^ rows[t + 1]
            assert (f >> (j + 47)) & 1
        print(
            "depth",
            j,
            "first",
            start,
            "period 8 prefix fixed from",
            start + 8,
            "through depth",
            top,
        )
    print("22 pairs outside those two depths", len(ranges) - w[112] - w[120])
    t, x = first[max(first)]
    print(
        "27 pairs at",
        t,
        x,
        "parent from j through j+55",
        "".join(str(rows[t] >> (t + x + i) & 1) for i in range(56)),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
