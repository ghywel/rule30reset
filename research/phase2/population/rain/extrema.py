"""Compare predictions and sharp extrema with all trimmed words through width 16."""

table = [[0, -3, -2, 0], [2, -2, -1, 1], [2, 0, 1, 3]]
import re
from collections import Counter, defaultdict


def nxt(x):
    y = "000" + x + "000"
    return "".join(
        str(int(l) ^ (int(c) | int(r))) for l, c, r in zip(y[1:-3], y[2:-2], y[3:-1])
    )


def ev(x, y):
    return Counter(zip("0" + x + "0", y))


def L(m, n):
    return n if n <= min(m, 2) else 3


def M(m, n):
    return 3 * min(n, 2 * m) // 2


def check(x):
    y = nxt(x)
    z = nxt(y)
    w = nxt(z)
    P, Q, U, V = map(lambda s: s.count("1"), (x, y, z, w))
    a = Q - P
    b = U - Q
    B, D, E, S = [ev(x, y)[(p, q)] for p, q in ["01", "10", "00", "11"]]
    B1, D1 = [ev(y, z)[(p, q)] for p, q in ["01", "10"]]
    J1, J2, J3 = [
        sum(
            l == "0" and i == "1" and (1 if j == "0" else 2 if k == "0" else 3) == h
            for l, i, j, k in zip("0" + x + "0", y, z[1:-1], w[2:-2])
        )
        for h in [1, 2, 3]
    ]
    rg = [(len(r), len(g) or 999) for r, g in re.findall("(1+)(0*)", x)]
    H = sum(g == 1 for r, g in rg)
    C = sum(g == 1 and r >= 2 for r, g in rg)
    K = S - H
    X = E - H
    assert a == sum(1 + 2 * (g > 1) - r for r, g in rg)
    assert b == sum(table[min(r, 3) - 1][min(g, 4) - 1] for r, g in rg)
    assert (
        B1 == 2 * (J2 + C)
        and D1 == K + J1
        and z
        and len(re.findall("(?=101)", y)) == H - C + J3
    )
    assert b <= min(P, (3 * P - Q) / 2, 2 * D)
    assert (b == P) == all((r == 2 and g == 1) or (r == 3 and g >= 4) for r, g in rg)
    assert (2 * b == 3 * P - Q) == all(r in {1, 3} and g >= 4 for r, g in rg)
    assert (b == 2 * D) == all(
        (r == 1 and (g == 1 or g >= 4)) or (r == 2 and g == 1) for r, g in rg
    )
    assert 12 * V + 21 * U <= 18 * P + 40 * Q
    assert (12 * V + 21 * U == 18 * P + 40 * Q) == all(
        r in {2, 3, 5} and g >= 6 for r, g in rg
    )
    lo = -3 * (K - 1) + (min(2, D) if H else L(K, D)) + L(K - 1, X)
    hi = -3 * (K - 1) + 2 * min(H, D) + M(K, max(0, D - H)) + M(K - 1, X)
    A = sum(r >= 2 for r, g in rg)
    G2 = sum(g == 2 for r, g in rg)
    G4 = sum(g >= 4 for r, g in rg)
    base = 2 * A - K - G2 + 2 * G4
    costs = sorted((r if r <= 2 else 0) for r, g in rg)
    lo1 = base - sum(costs[-K:])
    hi1 = base - sum(costs[:K])
    assert lo <= lo1 <= b <= hi1 <= hi, (x, lo, lo1, b, hi1, hi)
    return (B, D, E, S), (J1, J2, J3), P, Q, U, V, a, b, C, lo, hi, lo1, hi1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    groups = defaultdict(list)
    hist = defaultdict(list)
    for i in range(1, 2**16, 2):
        x = bin(i)[2:]
        c = check(x)
        groups[c[0]].append(c)
        hist[
            tuple(sorted(map(len, re.findall("1+", x)))),
            tuple(sorted(map(len, re.findall("0+", x)))),
        ].append(c)
    for vs in hist.values():
        assert min(c[7] for c in vs) == vs[0][11] and max(c[7] for c in vs) == vs[0][12]
    print("32768 trimmed words,", len(hist), "histogram groups")
    for vs in groups.values():
        assert min(c[7] for c in vs) == vs[0][9]
        assert max(c[7] for c in vs) == vs[0][10]
    print("checked", len(groups), "groups")
    x = "1"
    for i in range(31):
        x = nxt(x)
    print(x, check(x))
    for x in ["10000111", "11", "111", "11111"]:
        print(x, check(x))

reward = [[33, 63, 75, 99], [57, 75, 87, 111], [57, 99, 111, 135]]


def certificate(s, r, g):
    debt = 0
    for h in [r] if g == 1 else [r - 1, g - 2, 0]:
        if h == 0:
            s = min(3, s + 1)
        else:
            debt += reward[s - 1][min(4, h) - 1]
            s = 1
    return s, debt - 18 * r - 40 * (1 + 2 * (g >= 2))


for s, row in enumerate([[-13, -111, -12], [-1, -99, 0], [23, -75, 24]], 1):
    assert [max(certificate(s, r, g)[1] for r in range(1, 6)) for g in [1, 2, 6]] == row
    assert [
        (r, g)
        for r in range(1, 6)
        for g in range(1, 7)
        if s == 2 and certificate(s, r, g)[1] == 0
    ] == ([(2, 6), (3, 6), (5, 6)] if s == 2 else [])
print("Block certificate checked")
