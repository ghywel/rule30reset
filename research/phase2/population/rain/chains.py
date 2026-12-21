"""Trace links from actual first white dates. Test the finite construction in chains.md."""

from itertools import product


def r(x):
    return tuple(a ^ (b | c) for a, b, c in zip(x, x[1:], x[2:]))


def f(u):
    v = tuple(map(int, u))
    x = r((0,) + v)
    return "".join(map(str, x))


from collections import defaultdict


def chains(start={0}, N=170):
    q = start
    a = {j: 0 for j in start}
    h = defaultdict(list)
    rows = [set(q)]
    for t in range(1, N + 1):
        r = {
            j
            for j in range(min(q) - 1, max(q) + 2)
            if (j - 1 in q) ^ ((j in q) or (j + 1 in q))
        }
        for j in q - r:
            b = a.pop(j)
            z = h[j - 2, t - 2]
            p = (
                z[-1]
                if z
                and z[-1][-1][2] == t - 2
                and z[-1][-1][1] <= b
                and b < t - 2
                and b > 0
                else []
            )
            h[j, t].append(p)
            p.append((j, b, t))
        for j in r - q:
            a[j] = t
        rows.append(r)
        q = r
    seen = set()
    vals = []
    for z in h.values():
        for p in z:
            if p[0] in seen:
                continue
            seen.add(p[0])
            if p[-1][-1] + 2 > N:
                continue
            vals.append([(j, b, d - b) for j, b, d in p])
    return sorted(vals, key=lambda p: p[0][1]), rows


def twins(p):
    return sum(u[1] == v[1] for u, v in zip(p, p[1:]))


def verify(C, R):
    for p in C:
        j, b, L = p[0]
        if b == 0:
            continue
        assert L in (1, 2)
        if j + 1 in R[b - 1]:
            if L == 1:
                assert len(p) == 1
            else:
                G = min(i - j - 2 for i in R[b] if i > j + 1)
                n = (G + 2) // 4
                assert p[1 : n + 1] == [
                    (j + 2 * i, b + 2 * i - 1, 3) for i in range(1, n + 1)
                ]
                if G % 4 == 3:
                    assert p[n + 1] == (j + 2 * n + 2, b + 2 * n - 1, 5)
                else:
                    assert len(p) == n + 1
        elif len(p) > 1:
            assert p[1][1] == b
        for i, (x, t, l) in enumerate(p):
            assert l <= 3 * twins(p[: i + 1]) + 3
        x, t, l = p[-1]
        assert l <= 9
        if l == 9:
            assert (
                "".join(str(int(i in R[t + l - 1])) for i in range(x - 1, x + 4))
                == "11100"
            )
            assert (
                x + 2 in R[t + l]
                and x + 2 in R[t + l + 1]
                and x + 2 not in R[t + l + 2]
            )


if not __debug__:
    raise SystemExit("Run without -O")
C, R = chains(N=166)
for j, b, l in [
    (-2, [2, 3], [2, 3]),
    (1, [5, 5], [1, 3]),
    (23, [47, 48, 50], [2, 3, 3]),
    (27, [43, 44, 44, 45], [2, 3, 5, 6]),
    (7, [115, 115, 116, 116, 117, 117, 118, 122], [2, 4, 5, 7, 8, 10, 11, 9]),
]:
    assert [(j + 2 * i, t, L) for i, (t, L) in enumerate(zip(b, l))] in C
verify(C, R)
for n in range(1, 12):
    for bits in product([0, 1], repeat=n - 1):
        s = {i for i, k in enumerate(bits) if k} | {n - 1}
        C, R = chains(start=s, N=24)
        verify(C, R)
print("all complete chain assertions pass")


def lift(y, a, b):
    n = len(y)
    x = [1, 1, 0, 0, 0, 1] + [0] * (n - 3) + [a, b]
    for i in range(n - 1, 1, -1):
        x[i + 3] = y[i] ^ (x[i + 4] | x[i + 5])
    assert x[5] == 1
    assert "".join(map(str, x)).startswith(("1100011110", "11000111010"))
    assert f("".join(map(str, x)))[4:] == "".join(map(str, y))
    return x


for T in range(14):
    for k, s in enumerate(["1100011110", "11000111010"]):
        for h in range(4):
            y = list(map(int, s))
            for i in range(T + 1):
                y = lift(y, h % 2, h // 2)
            y[1] = 0
            C, R = chains({j - 4 for j, b in enumerate(y) if b}, N=220)
            p = next(p for p in C if p[0][0:2] == (0, 1))
            assert p[2 * T + 1][2] == 3 * T + 3
            assert twins(p[: 2 * T + 2]) == T
print("all lift assertions pass")
