"""Verify the four copies and both variable-length loops, without the promise search.
Run where strip.cpp wrote strategy-1-1.txt. Use verify.py to check its closure.
"""
from pathlib import Path
from verify import check

here = Path(__file__).resolve().parent
start = 47379193


def read(name):
    return [list(map(int, line.split())) for line in (here / name).read_text().splitlines()]


def centre(state):
    return (state >> 12) & 1


def events(x, y):
    # In order 00, 01, 10, 11. Keep the individual local coordinates.
    return [[j for j in range(26) if 2*((x >> j) & 1) + ((y >> j) & 1) == tag]
            for tag in range(4)]


def observation(a, b):
    tiles = [a, b, b, a]
    return [(len(cells), sum(cells)) for tag in range(4)
            for cells in [[j-90+26*i for i, tile in enumerate(tiles) for j in tile[tag]]]]


def verify():
    if not __debug__: raise RuntimeError('enable assertions')
    r = [0]*200 + [1] + [0]*200
    for t in range(179):
        r = [0] + [a ^ (b | c) for a, b, c in zip(r, r[1:], r[2:])] + [0]

    def strip(a, n):
        return sum(r[200+a+j] << j for j in range(n))

    w = strip(-112, 22)
    with open('strategy-1-1.txt') as f:
        assert next(f).split() == ['22', '574522']
        assert w == 4021879 and any(int(l.split()[0]) == w for l in f)
    paths = read('sync.txt')
    assert len(paths) == 4
    for i, p in enumerate(paths):
        assert p[0] == strip(-90+26*i, 26) and len(p) == 14 and p[-1] == start
    loops = read('loops.txt')
    assert len(loops) == 6
    for p in paths + loops:
        for x, y in zip(p, p[1:]):
            assert 0 <= x < 1 << 26 and 0 <= y < 1 << 26
            check(26, x, 1, y)
    print('true seed through 179, four strips synchronized at 192, state', start)
    # Identical lengths of the approach, period and return in both alternatives.
    cycles = []
    for bit in range(2):
        back, out, loop = loops[3*bit:3*bit+3]
        assert [len(p)-1 for p in [out, loop, back]] == [6, 2, 11]
        assert out[0] == back[-1] == start
        assert out[-1] == loop[0] == loop[-1] == back[0]
        assert all(centre(x) == bit for x in loop)
        cycles.append(out + loop[1:] + back[1:])
        print('bit', bit, 'centre on approach / loop / return',
              *(''.join(map(str, map(centre, p[1:]))) for p in (out, loop, back)))
    a, b = cycles
    for x, y, u, v in zip(a, a[1:], b, b[1:]):
        left, right = events(x, y), events(u, v)
        assert observation(left, right) == observation(right, left)
    print('all four event counts and first moments match on every paired edge')
    return paths, loops


if __name__ == '__main__':
    verify()
