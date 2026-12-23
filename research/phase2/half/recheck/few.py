"""Independent all-width reduction for one and two long gaps and direct controls."""
from itertools import combinations, product
from pathlib import Path


def step(x):
    return x ^ ((x << 1) | (x << 2))


def measures(x, t):
    s = format(x, 'b')
    for _ in range(t):
        x = step(x)
    return x.bit_count() - s.count('1')


def counts(x):
    s = format(x, 'b')
    return tuple(sum(s.startswith(w, i) for i in range(len(s))) for w in ['0000', '1001'])


def checks(x):
    ticks = [counts(x)]
    for _ in range(4):
        x = step(x)
        ticks.append(counts(x))
    return ticks[0][0], ticks[4][0], ticks[0][1], ticks[1][1], ticks[3][1]


def founder(pattern, runs, gaps):
    parts = ['1']
    gs = iter(gaps)
    for i, r in enumerate(runs):
        parts.append('01'*r)
        if i+1 < len(runs):
            parts.append('0'*(next(gs) if i in pattern else 0)+'1')
    return int(''.join(parts), 2)


def cases(h, fixed):
    for pat in combinations(range(3*h), h):
        for gaps in product(range(2, h+3 if fixed else 5), repeat=h):
            if fixed and sum(gaps)!=3*h:
                continue
            for runs in product(range(3), repeat=3*h+1):
                yield pat, runs, gaps


def extend(good, t, fixed):
    for pat, runs, gaps in good:
        for new in product(*[(r, r+1) if r==t else (r,) for r in runs]):
            for ng in product(*[(g,g+1,g+2) if not fixed and g==2*t else (g,) for g in gaps]):
                yield pat,new,ng


def test(h, fixed):
    queue = cases(h, fixed)
    for t in range(2, 11):
        target = measures(1, t)
        good = []
        for i, (pat, runs, gaps) in enumerate(queue, 1):
            y = founder(pat, runs, gaps)
            if measures(y, t)==target:
                good.append((pat,runs,gaps))
        print(h, 'same' if fixed else 'offset', t, i, len(good),
              format(founder(*good[0]),'b') if good else '-')
        if not good:
            return
        queue = extend(good, t, fixed)
    raise AssertionError('inconclusive')


def inspect():
    survivors = [0]*5
    targets = 1
    ref = [counts(targets)]
    for _ in range(4):
        targets=step(targets)
        ref.append(counts(targets))
    for seed in range(1, 2**17, 2):
        s = format(seed, 'b')
        alternating = s[:-1] == ('10'*len(s))[:len(s)-1]
        assert alternating == (not any(checks(seed)))
        x=seed
        for i, expect in enumerate(ref):
            if counts(x)!=expect:
                break
            survivors[i]+=1
            x=step(x)
    print('17-bit founders passing exact counts through t=0..4',survivors)
    for i, s in enumerate(['1000001','10001','1001','10111','1111']):
        q = checks(int(s,2))
        print('drop', i, s, q)
        assert q[i] and sum(q)==q[i]
    for name in ('three','offset'):
        for line in Path(__file__).with_name(name+'.txt').read_text().splitlines():
            t, tried, ok, s = line.split()
            if s=='-':
                continue
            y = int(s,2)
            assert s[0]==s[-1]=='1' and sum(len(g)>=2 for g in s.split('1'))==3
            assert name=='offset' or 2*s.count('1')-len(s)==1
            assert all(measures(1,i)==measures(y,i) for i in range(1,1+int(t)))
        assert ok=='0'
    x = int('1000010010110111110100011',2)
    y = 1
    print('three-gap example, t lead_seed lead_other (U,V)_seed (U,V)_other')
    for i in range(11):
        a,b=2*y.bit_count()-y.bit_length(),2*x.bit_count()-x.bit_length()
        print(i,a,b,counts(y),counts(x))
        assert (a==b)==(i<10)
        y,x=step(y),step(x)


if __name__=='__main__':
    for h in (1,2):
        for fixed in (True,False):
            test(h,fixed)
    inspect()
