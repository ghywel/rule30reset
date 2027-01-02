"""Independent construction of both ends in their inward coordinates."""

from collections import Counter
from itertools import product
from random import Random


def words(n):
    return map("".join, product("01", repeat=n))


def f(s):
    return "".join(str(int(a) ^ int(max(b, c))) for a, b, c in zip(s, s[1:], s[2:]))


def extend(x, lr):
    l, r = lr
    return f(r[-1] + l + x + r + l[0])


def schedule(b):
    i = len(b) // 2
    return [(b[:h], b[h:]) for h in range(i, len(b) - i + 1)]


def shape(pat, east):
    # Evaluate a guaranteed prefix of length D+q, independent of starting word.
    q = len(pat)
    d = sum(len(e[east]) for e in pat)
    assert d > q
    x = "0"
    for _ in range((d + q - 1) // (d - q) + 1):
        for lr in pat:
            x = extend(x, lr)
    z = (x[::-1] if east else x)[: d + q]
    seen = {}
    while z not in seen:
        seen[z] = len(seen)
        cone = z[: 2 * q + 1]
        if east:
            cone = cone[::-1]
        for _ in pat:
            cone = f(cone)
        z = z[1:] + cone
    h = seen[z]
    s = "".join(y[0] for y in seen)
    if not east:
        assert h == 0
    return s, h


def profile(pat):
    return [
        tuple(shape(pat[j:] + pat[:j], east) for east in (0, 1))
        for j in range(len(pat))
    ]


def val(sh, i):
    s, h = sh
    return s[h + (i - h) % (len(s) - h)]


def period(sh):
    s, h = sh
    return len(s) - h


def replay(pat, seed, ticks=25):
    prof = profile(pat)
    d = [sum(len(lr[j]) - 1 for lr in pat) for j in (0, 1)]
    blocks = max(
        (len(lr[j]) + sh[j][1] + d[j]) // d[j]
        for j in (0, 1)
        for lr, sh in zip(pat, prof)
    )
    y = seed
    for _ in range(blocks):
        for lr in pat:
            y = extend(y, lr)
    lo, hi = 0, len(y) - 1
    w, e = prof[0]
    m = ticks * (1 + max(len(a) for lr in pat for a in lr)) + 2
    start = -m
    x = "".join(
        val(w, i) if i < 0 else y[i] if i <= hi - e[1] else val(e, hi - i)
        for i in range(-m, hi + m + 1)
    )
    for t in range(ticks):
        j = t % len(pat)
        w, e = prof[j]
        a = lo - start
        b = hi - start + 1
        assert x[a : b - e[1]] == y[: len(y) - e[1]], (pat, seed, t)
        assert all(x[i] == val(w, i - a) for i in range(a))
        assert all(x[i] == val(e, b - 1 - i) for i in range(b - e[1], len(x)))
        if e[1]:
            assert x[b - e[1]] != y[-e[1]]
        x = f(x)
        start += 1
        y = extend(y, pat[j])
        lo -= len(pat[j][0])
        hi += len(pat[j][1])
    return prof


def failure(pat, prof, H, T=4):
    """Can one arbitrary eastern continuation match even the eastern strip for T ticks?
    x ends at the last retained cell. A step of size r needs r+1 new initial bits.
    The T old cells to its west are enough for all tested outputs.
    """

    def at(j, i):
        s, h = prof[j][1]
        return s[H + i] if H + i < h else val((s, h), H + i)

    x = "".join(at(0, i) for i in range(T, -1, -1))
    widths = []
    prefixes = {""}
    last = 0
    for t in range(1, T + 1):
        r = len(pat[(t - 1) % len(pat)][1])
        last += r
        goal = "".join(at(t % len(pat), i) for i in range(last, -1, -1))

        def ok(w, t=t, goal=goal):
            y = x + w
            for _ in range(t):
                y = f(y)
            return y.endswith(goal)

        prefixes = {w + s for w in prefixes for s in words(r + 1) if ok(w + s)}
        widths.append(len(prefixes))
        if not prefixes:
            return widths
    raise AssertionError((pat, H, widths))


def census():
    for n in (3, 4, 5, 6):
        C = Counter()
        for b in words(n):
            pat = schedule(b)
            p = replay(pat, "1")
            for a in ["0", "100101100"]:
                replay(pat, a)
            sig = period(p[0][0]), period(p[0][1]), tuple(e[1] for w, e in p)
            C[sig] += 1
            H = max(sig[2])
            if H:
                print("trim", b, H, "one less leaves", failure(pat, p, H - 1))
            if n == 4:
                print(b, sig, p)
        print(n, sorted(C.items()))
    rng = Random(553)
    controls = 0
    for _ in range(100):
        q = rng.randrange(1, 4)

        def edge():
            return "".join(rng.choices("01", k=rng.randint(1, 3)))

        pat = [(edge(), edge()) for _ in range(q)]
        if all(any(len(lr[j]) > 1 for lr in pat) for j in (0, 1)):
            replay(pat, edge())
            controls += 1
    print("other qualifying schedules", controls)
    for a in ("0", "1"):
        x = a
        for _ in range(12):
            x = extend(x, ("0", "0"))
            assert x[0] == a and x[-1] == a


if __name__ == "__main__":
    census()
