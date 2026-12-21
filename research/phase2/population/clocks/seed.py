"""Seed checks. Indices in each packed row increase from west to east."""

import runpy
from collections import Counter
from pathlib import Path

M = runpy.run_path(str(Path(__file__).with_name("jump.py")))
Record, read, west = (M[k] for k in ("Record", "read", "west"))


def generate(n):
    y = [1]
    for _ in range(n):
        x = y[-1]
        y.append((x << 2) ^ ((x << 1) | x))
    return y


class Relative:
    def __init__(self, t, x, y):
        self.t, self.x, self.y = t, x, y

    def __contains__(self, x):
        j = x + self.x + self.t
        return j >= 0 and bool((self.y[self.t] >> j) & 1)

    def __iter__(self):
        for j in range(-self.t, self.t + 1):
            if (self.y[self.t] >> (j + self.t)) & 1:
                yield j - self.x


def example(y, t, x, h):
    a = Relative(t, x, y)
    R = Record.from_row(a)
    bits = lambda z: format(z, "0" + str(h) + "b")[::-1]
    w = bits(read(a, -R.L - 1, -1, h))
    out = bits(R.post(a, h))
    assert out == "".join(
        str(int(0 in Relative(t + R.L + k, x, y))) for k in range(1, h + 1)
    )
    print(t, x, R.L, R.mode, w, bits(R.left(a, h)), out, R.following(a, h))


def small(y, n=512, h=6):
    # Scalar ordinary simulation compared with both post-flip procedures.
    counts = Counter()
    for t in range(n + 1):
        positions = [j for j in range(-t, t + 1) if y[t] >> (j + t) & 1]
        for x in range(-t, t + 1):
            a = {j - x for j in positions}
            R = Record.from_row(a)
            counts[R.mode] += 1
            s = t + R.L
            assert all((0 in Relative(k, x, y)) == R.black for k in range(t, s))
            assert (0 in Relative(s, x, y)) != R.black
            b = Relative(s, x, y)
            assert R.left(a, h) == read(b, -1, -1, h)
            assert R.right(a, h) == read(b, 1, 1, h)
            expected = sum((0 in Relative(s + i + 1, x, y)) << i for i in range(h))
            assert R.post(a, h) == expected
            assert R.one(a) == expected & 1
            q = next((i + 1 for i in range(h) if (expected >> i & 1) == R.black), None)
            assert R.following(a, h) == q
    print(
        "all seed sites through",
        n,
        "h",
        h,
        sum(counts.values()),
        sorted(counts.items()),
    )


def long_black(y, n=16384):
    counts = Counter()
    after = Counter()
    longest = (-1,)
    centre = []
    first = {}
    for t in range(1, n + 1):
        b = y[t] & ~(y[t - 1] << 1)
        for k in range(1, 9):
            b &= y[t + k] >> k
        L = 9
        while b:
            ends = b & ~(y[t + L] >> L)
            b ^= ends
            counts[L] += ends.bit_count()
            assert not ends & (
                (y[t + L + 1] >> (L + 1))
                ^ (y[t] << (L + 1))
                ^ (-1 if (L + 1) // 2 % 2 else 0)
            )
            while ends:
                v = ends & -ends
                ends ^= v
                x = v.bit_length() - 1 - t
                a = Relative(t, x, y)
                q = 1
                while not (y[t + L + q] >> (x + t + L + q)) & 1:
                    q += 1
                assert Record(True, L).following(a, q) == q
                h = 4 * ((L - 2) // 7)
                expected = sum(
                    ((y[t + L + i] >> (x + t + L + i)) & 1) << (i - 1)
                    for i in range(1, h + 1)
                )
                assert Record(True, L).post(a, h) == expected
                after[q] += 1
                first.setdefault(L, (t, x))
                if q > longest[0]:
                    longest = (q, t, x, L)
                if x == 0:
                    centre.append((t, L, q))
            L += 1
    print("newborns lasting at least nine ticks through", n, sum(counts.values()))
    print("black L", sorted(counts.items()))
    print("white q", sorted(after.items()))
    print("longest white q then t x L", longest)
    print("centre births", len(centre), "first", centre[:5])
    print("t x L mode west_input west_at_flip post_word next_length_if_observed")
    example(y, 35, 25, 8)
    example(y, *first[max(counts)], 4 * ((max(counts) - 2) // 7))
    example(y, longest[1], longest[2], longest[0])
    for t, L, q in centre[:3]:
        example(y, t, 0, 4 * ((L - 2) // 7))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    y = generate(16512)
    long_black(y)
    small(y)
