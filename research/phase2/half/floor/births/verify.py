"""Independent Rule 30 truth-table and finite rectangle tests for R456.

Run with Python 3 and assertions enabled. Indices in strings increase eastwards.
The three-tick checks enumerate forward histories, independently of the Lean inverse.
"""
from fractions import Fraction
from itertools import product
from collections import Counter
import random
import re


def step(row):
    return ''.join('1' if row[i:i+3] in {'001', '010', '011', '100'} else '0'
                   for i in range(len(row)-2))


def orbit(s, t):
    rows = [s]
    for _ in range(t):
        rows.append(step(rows[-1]))
    return rows


def small(rows, t, x):
    assert rows[t-1][x-t+1] == '1'
    s = rows[t][x-t-1:x-t+3]
    assert s.startswith('101') or s == '1001'
    return 1 if s.startswith('101') else 2


def local_tests():
    for k in (5, 7):
        for tail in product('01', repeat=6):
            rows = orbit('0'*k+'1'+''.join(tail), 4)
            j = small(rows, 3, k-1)
            if k == 7:
                assert j + small(rows, 4, k-2) == 3
    print('lengths 5 and 7: 64 eastern contexts each')
    for tail in product('01', repeat=8):
        rows = orbit('0'*16+'1'+''.join(tail), 10)
        assert any(rows[t][20-2*t:25-2*t] == '10001' and rows[t-1][22-2*t] == '1'
                   for t in range(7, 11))
    print('length 16: 256 eastern contexts')
    for word in ('1001001', '10010010010'):
        n = len(word)+6
        count = 0
        for i in range(1 << n):
            rows = orbit(format(i, f'0{n}b'), 3)
            if rows[3] != word:
                continue
            count += 1
            def uncharged(k):
                return rows[2][k+2] == '1' and rows[0][k:k+6] != '000001'
            if len(word) == 7:
                assert uncharged(0) or uncharged(3)
            else:
                assert uncharged(0)
        assert count == 64
        print(f'{word}: {count} histories from {1<<n} initial words')
    # Nothing resembling a general short-birth claim holds with just four whites.
    row = '000010011111'
    start = row
    for _ in range(3):
        nxt = step(row[-1]+row+row[0])
        assert '0000' in row*2
        assert '101' not in nxt*2
        for i in range(len(row)):
            if (nxt*2)[i:i+4] == '1001':
                assert (row*2)[i:i+4] == '0000'
        row = nxt
    assert row == start
    print('four-white counterexample: period 3, no new singletons or doubles')


def weights(j):
    m, b = divmod(j, 2)
    u, v = 3*m+b, m*(m+4)+b*(m+2)
    a = max(0, (j-3)//2)
    h = a//2
    e = max(int(j>=8), j//3-2)
    f = max(0, (j-14)//2)
    return u, v, a, h, e, f


def ratio(j):
    u, v, a, h, e, f = weights(j)
    return Fraction(u+a+2*h+3*e+f, v+2*a+3*h+5*e+2*f)


def certificate(lengths):
    assert lengths[1]+lengths[2] >= sum(b*(weights(j)[2]+weights(j)[4]) for j,b in lengths.items())
    assert lengths[2] >= sum(b*(weights(j)[3]+weights(j)[4]) for j,b in lengths.items())
    assert 4*lengths[3] >= sum(b*weights(j)[5] for j,b in lengths.items())
    x = sum(b*weights(j)[0] for j,b in lengths.items())
    y = sum(b*weights(j)[1] for j,b in lengths.items())
    return x, y


def rectangle(rows, label):
    K, N = len(rows[0]), len(rows)
    M = max(len(m[0]) for row in rows for m in re.finditer('0+', row))
    r = max(3, (M+1)//2)
    B = sum(row.count('1') for row in rows)
    d = 2*r+12
    selected = Counter()
    for t in range(1,N):
        for m in re.finditer('(?<=1)0+(?=1)', rows[t]):
            s, end = m.span()
            j = end-s
            if '1' not in rows[t-1][s-1:end+1]:
                continue  # inherited
            if j <= 3:
                if j == 3 and t+1 == N:
                    continue
            elif min(s,t,K-1-s,N-1-t) < d:
                continue
            selected[j] += 1
    x,y = certificate(selected)
    assert 0 <= K*N-B-(y-x) <= (8*r+24)*(K+N)
    assert x <= B+K+N
    assert 8*y <= (r+16)*x
    assert 8*K*N <= (r+16)*B+(65*r+200)*(K+N)
    if r == 3:
        assert 10*y <= 23*x
    print(f'{label}: {K} x {N}, longest {M}, {sum(selected.values())} selected births,'
          f' {sum(b for j,b in selected.items() if j>=16)} of length >=16')


def evolve(seed, ticks, width):
    out = []
    for _ in range(ticks):
        out.append((seed*((width+len(seed)-1)//len(seed)))[:width])
        seed = step(seed[-1]+seed+seed[0])
    return out


def periodic_tests():
    ncycles = 0
    for n in range(1,17):
        seen = set()
        for k in range(2**n):
            row = format(k, f'0{n}b')
            path = {}
            while row not in seen:
                seen.add(row)
                path[row] = len(path)
                row = step(row[-1]+row+row[0])
            if row not in path or '1' not in row:
                continue
            C = list(path)[path[row]:]
            ncycles += 1
            births = Counter()
            for t,s in enumerate(C):
                for x in range(n):
                    if s[x-1] == '0' or s[x] == '1':
                        continue
                    j = (s*2).index('1',x)-x
                    if any(C[t-1][(x+i)%n] == '1' for i in range(-1,j+1)):
                        births[j] += 1
            x,y = certificate(births)
            assert x == sum(s.count('1') for s in C) and y == n*len(C)
    print(f'nonzero periodic cycles at widths 1 through 16: {ncycles}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    local_tests()
    periodic_tests()
    rng = random.Random(456)
    for label,seed in [('checkerboard','10'),('wave','1100000100101000111110110'),
                       ('ether','1000000'),('ring23','10001010110010000000000'),
                       ('long black run', '1'*35 + '00010100' + '0'*21),
                       ('random ring',''.join(rng.choices('01',k=1009)))]:
        rectangle(evolve(seed,650,850),label)
    # No horizontal wrap in this last sample. Each tick discards one cell at either end.
    seed = ''.join(rng.choices('01',k=5600))
    rows = []
    for tick in range(1700):
        rows.append(seed[1700-tick:3900-tick])
        seed = step(seed)
    rectangle(rows, 'shrinking non-wrapped sample')
    for r in (3,4,5,6,7,8,10,16,32,64,128):
        best = min([Fraction(1,2)] + [ratio(j) for j in range(4,2*r+1)])
        assert best >= Fraction(8,r+16) and best > Fraction(3,r+4)
        print(f'r={r:3}: {best!s:7}   smooth {Fraction(8,r+16)!s:7}   previous {Fraction(3,r+4)}')
