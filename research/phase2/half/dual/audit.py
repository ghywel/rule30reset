"""Reproduce the report from committed populations and direct overlapping bit counts."""
import hashlib
from pathlib import Path
import sqlite3
import sys
import zlib

import numpy as np


def tick(x):
    return x ^ ((x << 1) | (x << 2))


def q(x):
    # Both endpoints of the window are bits of the word.
    z = x ^ ((1 << x.bit_length()) - 1)
    middle = (z >> 1) & (z >> 2)
    return (z & middle & (z >> 3)).bit_count() - (x & middle & (x >> 3)).bit_count()


def variants():
    hits = [[], []]
    for seed in range(1, 16384, 2):
        x = seed
        a = 0
        for m in range(1, 401):
            a += q(x)
            x = tick(tick(x))
            for i, target in enumerate((2*m, x.bit_count())):
                if a == target:
                    hits[i].append((seed, m))
    for h in hits:
        print('distinct seeds, total hits, m=1, last m', len(set(s for s, m in h)),
              len(h), sum(m == 1 for s, m in h), max(m for s, m in h))
    print('second test hits', hits[1])
    assert q(8) == 0 and q(16) == 1
    for m in range(1, 51):
        # Two isolated live cells, g whites, followed by an alternating extension.
        g = 12*m
        seed = (2 << g) + 1
        x, d = 1, 0
        for _ in range(2*m+1):
            d += 2*x.bit_count()-x.bit_length()
            x = tick(x)
        k = m*g - 2*m*m - m - 1 - d
        y = (seed << (2*k)) | (((1 << (2*k))-1)//3)
        a, x = 0, seed
        for j in range(1, m+1):
            assert q(x) == q(y) and q(tick(x)) == q(tick(y))
            a += q(y)
            x, y = tick(tick(x)), tick(tick(y))
            assert a > 2*j
            assert a < y.bit_count() if j < m else a == y.bit_count()
        assert x.bit_count()+k == y.bit_count()
    print('constructed first hits verified for m=1..50')


def counts(dbpath, n):
    con = sqlite3.connect(Path(dbpath).resolve().as_uri()+'?mode=ro', uri=True)
    buf = np.empty(n, dtype='<i8')
    i = 0
    while i < n:
        end, blob = con.execute('SELECT last_n,counts FROM batches WHERE last_n>? '
                                'ORDER BY last_n LIMIT 1', (i,)).fetchone()
        b = np.frombuffer(zlib.decompress(blob), dtype='<i8')
        assert end == i + len(b)
        buf[i:min(n, end)] = b[:n-i]
        i = end
    con.close()
    print('populations, SHA-256, little-endian 64 bits', n, hashlib.sha256(buf).hexdigest())
    return buf


def changes(r):
    return np.flatnonzero(np.sign(r[2:]) != np.sign(r[1:-1])) + 2


def census(dbpath):
    b = counts(dbpath, 2000001)
    n = np.arange(len(b)+1, dtype=np.int64)
    d = 2*np.r_[0, b.cumsum()] - n*n
    t = n[:-1:2]
    a = t*(t+2)//2 - np.r_[0, b[:-1].cumsum()[1::2]]
    p, r = a-t, a-b[::2]
    assert np.all(2*p == -d[::2]) and np.all(2*r == -d[1::2]-1)
    x, even, odd = 1, 0, 0
    for j in range(32769):
        assert b[2*j] == x.bit_count()
        assert even == a[j] and odd-t[j]-1 == r[j]
        even += q(x)
        x = tick(x)
        assert b[2*j+1] == x.bit_count()
        odd += q(x)
        x = tick(x)
    print('m B A d1 d2')
    for j in (1, 5000, 24554, 24555, 24559, 24585, 24592, 24594, 40000, 57556,
              150000, 212151, 212163, 500000, 1000000):
        print(j, b[2*j], a[j], p[j], r[j])
    for name, y in (('d1', p), ('d2', r)):
        c = changes(y)
        print(name, 'hits', np.count_nonzero(y[1:] == 0), 'sign changes', len(c),
              'first cluster [24555,24625]', sum(24555 <= j <= 24625 for j in c))
        print('closest', (1+np.flatnonzero(abs(y[1:]) == min(abs(y[1:])))).tolist(),
              'min through 24554, max to 57554', min(y[1:24555]), max(y[1:57555]))
        print('missing powers through exponent 20 (2) or 13 (3)',
              [base**k for base, limit in [(2, 20), (3, 13)] for k in range(1, limit+1)
               if not np.any(y[1:] % base**k == 0)])
    print('opposite signs at same m', np.count_nonzero((p[1:] < 0) != (r[1:] < 0)))
    print('full switches', len(changes(d)))
    xi = np.diff(p)[500:15000]
    norm = xi / np.sqrt(np.arange(500, 15000))
    print('mean, SD xi/sqrt(j)', round(norm.mean(), 6), round(norm.std(), 6))
    for label, x in [('raw', xi), ('normalised', norm)]:
        print(label, 'lags 1,2', [round(float(np.corrcoef(x[:-l], x[l:])[0,1]), 6)
                                  for l in (1,2)])
    print('SD of d1-d2 in 24555..24625', round((p-r)[24555:24626].std(), 6))
    for s, m in ((16, 1), (128, 5), (10140, 4264)):
        print('restart tick, m, A, B, even and odd leads', s, m, a[s//2+m]-a[s//2],
              b[s+2*m], d[s+2*m]-d[s], d[s+2*m+1]-d[s])
    # First completion in chronological order with any even restart tick.
    for second in (0, 1):
        seen = {}
        for j in range(1, len(p)):
            i = j-1
            seen.setdefault(int(d[2*i]) - second*(4*i+1), i)
            if int(d[2*j+second]) in seen:
                i = seen[int(d[2*j+second])]
                print('first completion, test, start tick, m, ending height, A, B',
                      second+1, 2*i, j-i, 2*j+second, a[j]-a[i], b[2*j])
                break


if __name__ == '__main__':
    census(sys.argv[1])
    variants()
