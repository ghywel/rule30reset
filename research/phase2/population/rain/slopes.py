"""Aging along the two borders of every right-edge triangle through 2^20."""

from collections import Counter


def extra(x, j):
    # Here increasing j means west. x has black bit j.
    assert (x >> j) & 1
    u = x >> j
    z = ~(u ^ (u >> 1))
    return (z & -z).bit_length() - 1


def check(n):
    x = 1
    mask = (1 << 256) - 1
    modes = {}
    schedule = {}
    count = 0
    for t in range(1, n + 1):
        y = (x ^ ((x << 1) | (x << 2))) & mask
        J = ((y >> 1) & -(y >> 1)).bit_length() - 1
        assert 0 <= J < 235
        if t in schedule:
            for j, e in schedule.pop(t):
                assert not (x >> (j - 1)) & 1 and extra(y, j) == e
                count += 1
        if J:
            k = (t & -t).bit_length() - 1
            e = extra(y, J + 1)
            other = 0 if e else extra(y, J + 2) + 1
            a = e + other
            assert (a > 1) == (not (x >> (J + 3)) & 1)
            if k not in modes:
                modes[k] = J, Counter()
            w, values = modes[k]
            assert w == J
            values[a] += 1
            for h in range(1, J // 2 + 1):
                west = other if h % 2 else e
                east = 1 if J - 2 * h >= 2 else 0 if J == 2 * h else west + 2
                schedule.setdefault(t + h, []).extend([(J + 1, west), (2 * h, east)])
        x = y
    print(
        "through",
        n,
        "checked births",
        count,
        "pending",
        sum(map(len, schedule.values())),
    )
    for k, (w, v) in modes.items():
        if k + 1 in modes:
            stride = modes[k + 1][0] - w
            if stride >= 3:
                assert len({a > 1 for a in v}) == 1
            if stride == 2 and sum(v.values()) >= 2:
                assert 2 * v[1] == sum(v.values())
        print(k, w, sorted(v.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check(1 << 20)
