"""Finite controls for local.md. White is None. A black clock is extra ticks."""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rain"))
from countdown import encode, tick


def lock(a):
    return (1, 1, 0, 0, 0, 1, 1, 1, 1 - a, a, 0)


def pullback(word, right=(0, 0)):
    rev = list(reversed(right))
    for b in reversed(word):
        rev.append(b ^ (rev[-1] | rev[-2]))
    return (1, 1, 0, *reversed(rev))


def run_locks(n):
    word = lock(0)
    for i in range(n - 1):
        word = pullback(word, (i % 2, i // 2 % 2))
    # The two starts agree from 0 east, with clocks 1 and 2 at 0.
    x = {i for i, b in enumerate(word) if b}
    y = x | {-2, -3}
    for t in range(n + 1):
        a, b = encode(x), encode(y)
        k = 4 * t
        assert (a[k], b[k]) == (1 + 3 * t, 2 + 3 * t)
        assert not any(j > t for j in x ^ y)
        assert all(a.get(j) == b.get(j) for j in x | y if j > k)
        if t < n:
            assert tuple(int(k + j in x) for j in range(11)) in (lock(0), lock(1))
            x, y = tick(x), tick(y)
    print("locks", n, "site", k, "extra ticks", a[k], b[k])


def tag(x, f):
    return None if x is None else f(x)


def augmented(row, clocks, j, k):
    # One additional anchor at offset k for k>0, plus the visible tag.
    a = clocks.get(j)
    return (None if a is None else min(a, k), j - k in row)


def augmented_step(triple, k):
    # Offsets 0 and k cover all the colour inputs for k <= 3.
    colour = {}
    for j, (a, anchor) in zip((-1, 0, 1), triple):
        assert colour.setdefault(j, a is not None) == (a is not None)
        assert colour.setdefault(j - k, anchor) == anchor
    child = [colour[j - 1] ^ (colour[j] | colour[j + 1]) for j in range(0, -k - 1, -1)]
    depth = 0
    while depth < k and child[depth] != child[depth + 1]:
        depth += 1
    return (depth if child[0] else None, child[k])


def check():
    # Probe site 0 with a white exterior east of site +1. This also makes
    # collisions with a reduced west window independent of extra east input.
    tests = [
        (f"clip {k}", lambda a, k=k: min(a, k), r)
        for k, r in enumerate([1, 2, 3, 3, 4, 4, 4])
    ]
    tests.extend((f"mod {m}", lambda a, m=m: a % m, 4) for m in (2, 3, 5))
    tests.extend(
        (f"multiple of {m}", lambda a, m=m: a % m == 0, m + 1) for m in (3, 5, 7, 9)
    )
    laws = [{} for _ in tests]
    shorter = [{} for _ in tests]
    failed = [False] * len(tests)
    alphabet = [set() for _ in range(4)]
    n = 0
    for width in range(15):
        for word in product((0, 1), repeat=width):
            n += 1
            row = {2 - width + i for i, b in enumerate(word) if b}
            child = tick(row)
            old, new = encode(row), encode(child)
            for i, (_, f, r) in enumerate(tests):
                before = tuple(tag(old.get(j), f) for j in range(-r, 2))
                after = tag(new.get(0), f)
                assert laws[i].setdefault(before, after) == after
                if shorter[i].setdefault(before[1:], after) != after:
                    failed[i] = True
            for k in range(4):
                states = [augmented(row, old, j, k) for j in (-1, 0, 1)]
                alphabet[k].add(states[1])
                assert augmented_step(states, k) == augmented(child, new, 0, k)
    assert all(failed)
    assert list(map(len, alphabet)) == [2, 4, 6, 8]
    print(n, "padded words, widths 0..14, target 0, last input site +1")
    for (name, _, r), law in zip(tests, laws):
        print(name, "west", r, "distinct windows", len(law), "shorter fails")
    print("radius-one refined alphabet sizes K=0..3", *map(len, alphabet))


def long_run(t):
    x = set(range(1, 2 * t + 1))
    y = x | {0}
    for _ in range(t):
        x, y = tick(x), tick(y)
    assert encode(x)[t + 2] >= 2 and encode(y)[t + 2] == 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
    for a, p, q in product((0, 1), repeat=3):
        w = pullback(lock(a), (p, q))
        assert w[:11] == lock(int(not a and (p or q)))
    print("all 8 lock pullbacks checked")
    for n in (1, 2, 4, 8, 16, 32, 64):
        run_locks(n)
        long_run(n)
    print("long-run split witnesses at all the same horizons")
