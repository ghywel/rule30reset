"""R555–557. Independent finite checks on ordinary rows. No Lean or kit imports."""

from collections import Counter
from fractions import Fraction

from profiles import extend, f, schedule, words

M = "0000111010110111110011000101001"
LEFT = [0, 8, 20, 29, 11, 7, 21, 22]
EAST = ["0000", "0100", "0111", "1011", "0010", "0100", "1101", "1011"]


def w(i):
    return M[i % 31]


def moves():
    step = {}
    for s in words(5):
        a, b, c, d, e = map(int, s)
        assert f(f(s)) == str(a ^ ((b == c) and (d | e)))
        step[s] = s[1:] + f(f(s))
    assert step["00000"] == "00000"
    assert len({(M * 2)[j : j + 5] for j in range(31)}) == 31
    for j in range(31):
        assert step[(M * 2)[j : j + 5]] == (M * 2)[j + 1 : j + 6]
    assert f(M[-1] + M + M[0]) == M[17:] + M[:17]
    # The rightward recurrence need not be a permutation.
    s = set(words(5))
    while True:
        y = {u[1:] + f(f(u[::-1])) for u in s}
        if y == s:
            break
        s = y
    assert s == {"00000"} | {
        (u * 2)[i : i + 5] for u in ("1000", "0111") for i in range(4)
    }
    print("left and right recurrent 5-bit states", 32, len(s))


def splices():
    for b in range(8):
        pat = schedule(format(b, "03b"))
        for n in range(1, 6):
            for x in words(n):
                if b == 2 and x.endswith("0") and n > 1:
                    continue
                margin = 70
                a = (
                    "".join(w(i + LEFT[b]) for i in range(-margin, 0))
                    if b
                    else "0" * margin
                )
                if b == 2 and x == "0":
                    a = a[:-3] + "011"
                y = a + x + EAST[b] * 20
                for t in range(24):
                    assert x == y[margin : margin + len(x)]
                    r = pat[t % 2]
                    margin -= len(r[0]) + 1
                    x, y = extend(x, r), f(y)
    # The eastern end beginning with two cells a0 is impossible. The last
    # old site and all newly added eastern ones must match at each step.
    for a in "01":
        x = a + "0"
        pre = {""}
        counts = []
        right = 0
        for t in range(5):
            lr = schedule("010")[t % 2]
            x = extend(x, lr)
            right += len(lr[1])

            def ok(v, a=a, t=t, lr=lr, x=x):
                y = a + "0" + v
                for _ in range(t + 1):
                    y = f(y)
                return y[-len(lr[1]) - 1 :] == x[-len(lr[1]) - 1 :]

            pre = {v + u for v in pre for u in words(len(lr[1]) + 1) if ok(v + u)}
            assert all(len(v) == right + t + 1 for v in pre)
            counts.append(len(pre))
        assert counts == [1, 1, 2, 3, 0]
    print("010 with last two bits a0, possible initial east prefixes", counts)


def front(p, word, t):
    # Arbitrary finite replacement on [0,len(word)), then shrinking cones.
    assert w(p) != word[0]
    a = -2 * t - 2
    y = (
        "".join(w(p + j) for j in range(a, 0))
        + word
        + "".join(w(p + j) for j in range(len(word), len(word) + 2 * t + 20))
    )
    for _ in range(t):
        y = f(y)
        a += 1
    m = next(i for i, v in enumerate(y) if v != w(a + i + p + 17 * t))
    return a + m, y[m : m + 12]


def locks():
    assert front(3, "1", 8)[0] == -6
    assert front(21, "01010001001101000001111", 1)[0] == 19
    assert front(12, "10000001000111101001", 2)[0] == 16
    j, x = front(22, "1", 57)
    assert (j, x) == (3, "110011110010")
    ds = (-1, 0, -1, -1, 0, 0, -1, -1, 1, -1, 1, -1, 1)
    q = (j + 22 + 17 * 57) % 31
    assert q == 2 and sum(ds) == -4
    queue = [(0, x)]
    for r, v in queue:
        p = (q + 17 * r + sum(ds[:r])) % 31
        assert v[0] != w(p)
        k = ds[r] + 1
        for a in words(k):
            u = f(w(p - 2) + w(p - 1) + v + a)
            assert u[:k] == "".join(w(p + 16 + i) for i in range(k))
            pair = ((r + 1) % 13, u[k:])
            if pair not in queue:
                queue.append(pair)
    assert len(queue) == 50
    print(
        "closed moving windows",
        len(queue),
        "first-return phase words",
        sum(r == 0 for r, _ in queue),
    )


def back():
    # 0010 read right to left synchronises the two-bit inverse of Rule 30.
    out = set()
    for x in words(2):
        for b in "0100":
            x = str(int(b) ^ int(max(x))) + x[0]
        out.add(x)
    assert len(out) == 1 and "0010" in M
    flips = {0}
    for t in range(1, 101):
        p = 21 - 17 * t
        a, b = min(flips), max(flips)
        u, v = w(p + b), w(p + b + 1)
        pre = set()
        for j in range(b, a - 40, -1):
            target = int(w(p + 17 + j)) ^ (j in flips)
            z = str(target ^ int(max(u, v)))
            if z != w(p + j - 1):
                pre.add(j - 1)
            u, v = z, u
        assert min(pre) == -14 * t and max(pre) == -t
        flips = pre
    print("exact finite past at 100 ticks", min(flips), max(flips), len(flips))


def traces(T=13000):
    # Enough left input for all possible westward differences. The right
    # periodic tail differs from M within 31 sites after the eastern cone.
    for b in range(1, 8):
        j = -2 * T - 2
        p = LEFT[b]
        s = "".join(w(i + p) for i in range(j, 0)) + "1" + EAST[b] * (T // 2 + 10)
        x = int(s[::-1], 2)
        a = (j + p) % 31
        y = int((M * (len(s) // 31 + 2))[a : a + len(s)][::-1], 2)
        mask = (1 << len(s)) - 1
        positions = []
        for t in range(T):
            u = x ^ y
            assert u
            pos = j + (u & -u).bit_length() - 1
            assert -t <= pos <= t + 31
            positions.append(pos)
            mask >>= 2
            x = (x ^ ((x >> 1) | (x >> 2))) & mask
            y = (y ^ ((y >> 1) | (y >> 2))) & mask
            j += 1
        h = Counter(positions[i] - positions[i - 92] for i in range(200, T))
        print(
            format(b, "03b"),
            "shift -14 among",
            T - 200,
            h[-14],
            "other shifts",
            T - 200 - h[-14],
        )


def mirror():
    # Parallel truth tables. Bit i of each integer represents one possible initial row.
    for k in range(1, 6):
        n = 4 * k + 1
        size = 1 << n
        unit = (1 << size) - 1
        x = [(unit // ((1 << (1 << i)) + 1)) << (1 << i) for i in range(n)]

        def run(y, k=k):
            for _ in range(k):
                y = [a ^ (b | c) for a, b, c in zip(y, y[1:], y[2:])]
            return y

        y = run(x)
        fwd = run(y[::-1])[0]
        c = 1 - 2 * Fraction((y[-1] ^ x[2 * k]).bit_count(), size)
        acc = 1 - Fraction((fwd ^ x[2 * k]).bit_count(), size)
        assert 2 * acc == 1 + c * c
        print("mirror k, correlation, match, best", k, c, acc, (1 + abs(c)) / 2)


def erase():
    # Each possible completion of the 15-input cone. Index bad prefixes by
    # their differences from the observed 10 bits. A mask forces 10 iff
    # it meets the set of differing positions of every bad completion.
    x = "1"
    for _ in range(132):
        x = f("00" + x + "00")
    seen = x[125:140]
    assert seen == "010000111000111"
    bad = set()
    for s in words(15):
        y = s
        for _ in range(6):
            y = f(y)
        if y[1] + f(y) != "10":
            bad.add(int(s[:10], 2) ^ int(seen[:10], 2))
    ok = [m for m in range(1024) if all(m & d for d in bad)]
    best = min(m.bit_count() for m in ok)
    choices = [format(m, "010b") for m in ok if m.bit_count() == best]
    print(
        "prefixes forcing 10",
        1024 - len(bad),
        "smallest subsets of this prefix",
        best,
        choices,
    )
    assert best == 9 and choices == ["1111011111", "1111111011", "1111111101"]


if __name__ == "__main__":
    moves()
    splices()
    locks()
    back()
    traces()
    mirror()
    erase()
