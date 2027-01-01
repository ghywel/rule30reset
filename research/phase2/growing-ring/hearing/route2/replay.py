"""Independent integer and string checks for the wall witnesses and both fronts.

Run with Python 3, optionally adding --draw to regenerate fronts.svg. The
picture plots the first difference from the moving 28-cell template. A step
other than six or an alternating three and nine would contradict the theorem.
"""
from itertools import product
from pathlib import Path
import random
import re
import sys

ROOT = Path(__file__).resolve().parent
Q = '1001111110000011000101101100'
BITS = '01'


def tile(t, x, z=14):
    return Q[(z-x+6*t) % 28]


def rule(a, b, c):
    return str(int(a) ^ (int(b) | int(c)))


def least(s):
    return next(p for p in range(1, len(s)+1) if s[p:]+s[:p] == s)


def walls():
    for w, start in [('1', '10111110'), ('0', '10110001000001111')]:
        rows = [start]
        for t in range(288):
            a = '1'+rows[-1]+w
            rows.append('010'[t%3]+''.join(rule(*u) for u in zip(a, a[1:], a[2:])))
        for j in range(145):
            col = ''.join(row[-1-j] for row in rows if len(row)>j)
            assert col[36:] == col[:-36] and least(col[:36]) == 36
        print('wall', w, start, '010 repeated, all 145 sampled single depths have least period 36 in the sample')


def pre(word, u, v):
    """Five known cells of the child and two right carry bits."""
    out = u+v
    for b in reversed('10001'+word):
        out = rule(b, out[0], out[1])+out
    return out


def mismatches(u, v):
    return next((i for i, (x,y) in enumerate(zip(u,v)) if x != y), 28)


def coarse(words, base):
    # Shorten many branches to the common prefix at each defect location.
    groups = {}
    for w in words:
        d = mismatches(w, base)
        s = groups.get(d, w)
        while not w.startswith(s):
            s = s[:-1]
        groups[d] = s
    return set(groups.values())


def reduce(width):
    base = ''.join(tile(0,i) for i in range(28))
    assert base == '1000001111110010011011010001'
    assert ''.join(tile(0,i) for i in range(-5,0)) == '10001'
    pool = {base[:i]+str(1-int(b)) for i,b in enumerate(base)}
    tables = []
    for step in range(32):
        new = set()
        for s in pool:
            for u,v in product(BITS, repeat=2):
                z = pre(s,u,v)[:width]
                if z[0] == '0':
                    z = '0'
                if not z.startswith(base):
                    assert not base.startswith(z)
                    new.add(z)
        if step < 5:
            new = coarse(new, base)
        else:
            new = {z for z in new if not any(z[:j] in new for j in range(1,len(z)))}
        if pool == new:
            break
        tables.append(new)
        pool = new
    edges = {(mismatches(s,base), mismatches(pre(s,u,v),base))
             for s in pool for u,v in product(BITS, repeat=2)}
    return tables,edges


def audit():
    for i,t in product(range(28),range(14)):
        assert tile(t+1,i) == rule(tile(t,i-1),tile(t,i),tile(t,i+1))
        assert least(''.join(tile(k,i) for k in range(14))) == 14
        assert tile(t,14-t) == '1'
    print('28 spatial phases, 14 temporal phases, black diagonal and exact period verified')
    walls()
    tables,edges = reduce(38)
    assert edges == {(0,0),(19,22),(22,19)}
    assert (19,19) in reduce(37)[1]
    print('width 38, excluding the complete block:', [len(stage) for stage in tables])
    print('child to parent', sorted(edges), 'width 37 still allows 19 to 19')
    src = (ROOT/'Rhythm.lean').read_text()
    assert len(tables)==12
    for j,stage in enumerate(tables,1):
        if j==12:
            text = src.split('def at19 :')[1].split('private def stage0')[0]
            actual = {'0'}
        else:
            text = src.split(f'private def step{j} :')[1].split('private def stage')[0]
            actual = set()
        actual.update(re.findall(r'word "([01]+)"',text))
        assert stage == actual
    print('all twelve Lean tables reproduced')
    return {mismatches(s,''.join(tile(0,i) for i in range(28))):s
            for s in sorted(tables[-1])}


def histories(words, delta, ticks, random_seed):
    """A genuine finite spacetime window. Arbitrary eastern suffix at the last tick."""
    rng = random.Random(random_seed)
    offset = {0:0, 3:19, -3:22}[delta]
    z = 14-offset
    key = offset + (delta if ticks%2 else 0)
    r = 6*ticks-offset
    s = words[key]
    lo,hi = -50-ticks, 8*ticks+70
    row = {i:tile(ticks,i,z) if i<r else s[i-r] if i<r+len(s) else rng.choice(BITS)
           for i in range(lo,hi+1)}
    rows = [row]
    for t in range(ticks,0,-1):
        parent = {hi:rng.choice(BITS),hi+1:rng.choice(BITS)}
        for i in range(hi,lo,-1):
            parent[i-1] = rule(row[i],parent[i],parent[i+1])
        rows.append(parent)
        row = parent
    rows.reverse()
    for t,row in enumerate(rows):
        assert next(i for i in range(lo,hi) if row[i] != tile(t,i,z)) == 6*t+delta*(t%2)
        if t:
            a = rows[t-1]
            assert all(rule(a[i-1],a[i],a[i+1]) == row[i] for i in range(lo+1,hi))
    return rows, z


if __name__ == '__main__':
    words = audit()
    for delta,n,k in product([0,3,-3],[1,2,11,12,51,52],range(8)):
        histories(words,delta,n,k)
    print('144 finite histories reconstructed and checked forwards, 1 to 52 ticks')
    if '--draw' in sys.argv:
        from picture import draw
        draw(ROOT/'fronts.svg', [histories(words,j,8,42) for j in (0,-3,3)], tile)
