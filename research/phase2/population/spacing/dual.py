"""Check all counts with the infinite ruler, then uniqueness of the balanced ruler."""
from collections import Counter
from itertools import product


def sites(row):
    return tuple(i for i, v in enumerate(row) if v), tuple(i for i, v in enumerate(row) if not v)


def signed_histogram(row, ref=None):
    b, w = sites(row)
    y, z = sites(ref) if ref else (range(0, 2*len(b), 2), range(1, 2*len(w)+1, 2))
    d = Counter(j-u for j, u in zip(b, y))
    d.subtract(v-j for j, v in zip(w, z))
    return +d, -d


def check(n):
    for row in product((0, 1), repeat=n):
        diff = n-2*sum(row)
        assert signed_histogram(row) == (Counter(range(diff+1, 1)), Counter(range(1, diff+1)))


def unique(t):
    rows = [row for row in product((0, 1), repeat=2*t+1) if sum(row) == t+1]
    works = [ref for ref in rows if all(signed_histogram(row, ref) == (Counter({0:1}), Counter())
                                      for row in rows)]
    assert works == [(1, 0)*t+(1,)]
    print('t', t, 'references', len(rows), 'only', ''.join(map(str, works[0])))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for n in range(1, 17):
        check(n)
    print('All 131070 words through width 16 checked')
    for t in range(1, 7):
        unique(t)
