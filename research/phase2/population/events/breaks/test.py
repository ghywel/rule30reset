"""Independent shrink-cone, seed and planted-patch controls.  Pass the seed.cpp strip."""
from collections import Counter, defaultdict
from random import Random
from struct import iter_unpack
import sys

from predict import forecast, bit


def mask(a, b):
    return ''.join(s for i, s in enumerate('WCE') if not ((a | b) >> i) & 1)


def check_all():
    # 8 transitions from 19 bits.  Beyond the cone only survival is checked.
    kinds = Counter()
    for n in range(1 << 19):
        x = n
        y = forecast([(n >> j) & 1 for j in range(19)], 8)
        for t in range(1, 9):
            a = x
            x = ((x << 1) ^ (x | x >> 1)) & 524287
            m = mask(a >> 8, x >> 8)
            if m:
                assert (y.ticks, y.columns) == (t, m), (n, t, m, y)
                kinds[m] += 1
                break
        else:
            assert y.ticks > 8
            kinds['later'] += 1
    print('All 19-bit cones', sum(kinds.values()), sorted(kinds.items()))


def planted():
    # Deliberately include masking tails, close races, distant west and distant east.
    rng = Random(346)
    count = 0
    ties = Counter()
    for p in range(5):
        for u in range(1, 52):
            for outside in range(32):
                for delta in [-4, -2, -1, 0, 1, 7, 12, 17, 23]:
                    d = max(1, 3*u + delta)
                    w = d + 3
                    row = [rng.randrange(2) for _ in range(w+u+11)]
                    for i in range(-d, u+3):
                        row[w+i] = bit(p+i) ^ (i in (-d, u+2))
                    for i in range(5):
                        row[w+3+u+i] = (outside >> i) & 1
                    y = forecast(row, w)
                    # Unbounded integer with 200 extra white sites on the west.
                    x = sum(b << (i+200) for i,b in enumerate(row))
                    for t in range(1, d+3):
                        a = x
                        x = (x << 1) ^ (x | (x >> 1))
                        j = 200+w
                        if ((x | a) >> j) & 7 != 7:
                            m = mask(a >> j, x >> j)
                            assert (y.ticks, y.columns) == (t, m), (d, u, p, t, m, y)
                            if y.east_time == y.west:
                                ties[m] += 1
                            count += 1
                            break
                    else:
                        raise AssertionError(y)
    print('Planted patches', count, 'ties', sorted(ties.items()))


def sample(path):
    with open(path, 'rb') as raw:
        rows = [v for v, in iter_unpack('<Q', raw.read())]
    col = [(v >> 31) & 7 for v in rows]
    t = len(col)
    first = late = ends = 0
    counts = Counter()
    causes = Counter()
    largest = {}
    histories = defaultdict(dict)
    for s in reversed(range(len(rows)-1)):
        if (col[s] | col[s+1]) != 7:
            t = s+1
            actual = mask(col[s], col[t])
        if t == len(rows):
            ends += 1
            continue
        n = t-s
        if n > 30:
            raise ValueError('Need a wider seed strip')
        # No completion of the strip can affect a decision within 30 ticks.
        row = [(rows[s] >> i) & 1 for i in range(64)]
        y = forecast(row, 31)
        assert (y.ticks, y.columns) == (n, actual), (s, n, actual, y)
        counts[actual] += 1
        if n >= 4:
            late += 1
            causes['E earlier' if y.east_time < y.west else
                   'tie' if y.east_time == y.west else 'W earlier', actual] += 1
        if y.phase != -1:
            first += 1
        if s == 0 or (col[s-1] | col[s]) != 7:
            if actual not in largest or n >= largest[actual][0]:
                largest[actual] = n, s, y
        if n >= 4:
            histories[bytes(col[s:t])][actual] = s
    print('Seed', len(rows), 'decided', sum(counts.values()), 'unfinished', ends)
    print('By outcome', sorted(counts.items()), 'use clocks', first)
    print('Three or more active transitions', late)
    for k,v in sorted(causes.items()):
        print(*k, v)
    for k,(n,s,y) in sorted(largest.items()):
        print('Farthest', k, 'launch', s, 'empty', s+n, y)
    for distinct in [2, 3, 4]:
        h = max((h for h,d in histories.items() if len(d)>=distinct), key=len, default=None)
        if h:
            print('Identical rows on WCE through last pre-break row',len(h),sorted(histories[h].items()))
    for s in (0, 589059, 652709, 410985):
        print(s,forecast([(rows[s] >> i) & 1 for i in range(64)],31))


if __name__ == '__main__':
    check_all()
    planted()
    sample(sys.argv[1])
