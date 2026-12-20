"""Check a local test that tells which way the Rule 30 movie runs."""
from itertools import product
from sys import argv
import numpy as np
from pathlib import Path
import runpy

load = runpy.run_path(str(Path(__file__).with_name("walks.py")))["load"]


def table(w):
    m = 1 << w
    a = np.zeros((m, m), dtype=int)
    for u in range(4*m):
        v = u ^ ((u >> 1) | (u >> 2))
        a[(u >> 1) % m, v % m] += 1
    blocked = a.T == 0
    print(w, 'blocked forward weight', a[blocked].sum(), 'of', 4*m)
    assert a[blocked].sum() == (4 if w == 2 else 20)
    if w == 3:
        for u,v in zip(*np.nonzero(a*a.T)):
            assert u%2 == v%2
    else:
        assert a[0,1]*a[1,0] > 0
        for u,v in zip(*np.nonzero(a)):
            assert blocked[u,v] == ((v>>1)==1 and (v&1)==u>>1)
    return a


def theory(k):
    # k transitions, plus one future colour at the eastern sensor.
    f, g = 0, 1
    for _ in range(k+4):
        f, g = g, f+g
    return (f+1)/(2**(k+2))


def check():
    for k in range(1,13):
        n = sum(all(not y[t+1] or y[t]==y[t+2] for t in range(k))
                for y in product((0,1), repeat=k+2))
        assert n == round(theory(k)*2**(k+2))
    for k in range(1,8):
        # All input rows in the full three-column cone.
        z = np.arange(1 << (3+2*k))
        ok = np.ones_like(z,dtype=bool)
        for j in range(k,0,-1):
            old = (z >> j)&7
            z = z ^ ((z >> 1) | (z >> 2))
            ok &= T3[(z >> (j-1))&7,old] > 0
        assert 3/8 <= ok.mean() * (1<<k) <= 1
        print('three undecided',k,int(ok.sum()),len(ok))


def film(label, w, x, y):
    print('film', label, len(x))
    a = x+2*y
    b = w+2*a
    for m,v in [(T2,a),(T3,b)]:
        assert (m[v[:-1],v[1:]] > 0).all()
        hit = m[v[1:],v[:-1]] == 0
        if m is T3:
            assert (hit | (w[:-1]==w[1:])).all()
        else:
            assert np.array_equal(hit[:-1], (y[1:-1]==1) & (y[:-2]!=y[2:]))
        idx = np.flatnonzero(hit)
        print('width', 2 if m is T2 else 3, 'hits',len(idx),
              'fraction', f'{hit.mean():.7f}', 'max undecided incl ends',
              int(np.diff(np.r_[-1,idx,len(hit)]).max()-1))
        ok = ~hit
        for k in [1,2,4,8,16,32]:
            law = [theory(k)] if m is T2 else [(3/8)*2**(-k),2**(-k)]
            print('undecided',k,f'{ok.mean():.8f}',*(f'{q:.8g}' for q in law))
            ok = ok[:-k] & ok[k:]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    T2,T3=table(2),table(3)
    check()
    raw=load(argv[1],'extend.cols').reshape(-1,4)
    c,w,e=(np.ascontiguousarray(raw[:,j]-48) for j in range(3))
    film('seed',w,c,e)
    film('last',w[-2**22:],c[-2**22:],e[-2**22:])
    for i in (1,2):
        q=load(argv[2],f'ctrl{i}.quad')
        film('random'+str(i), *((q>>j)&1 for j in [2,1,0]))
