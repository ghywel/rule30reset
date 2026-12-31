"""Cross-check formulas with the literal circular rule. No external packages."""
from itertools import product
from pathlib import Path
from audit import ring, value

def invert(new, east):
    # Put the old inserted site last, then start decoding there.
    out = new if east else new[1:] + new[:1]
    v = [1, 0]   # the bit to the right is masked on the first step
    for y in out[:0:-1]:
        v.insert(0, y ^ (v[0] | v[1]))
    if out[0] != 1 ^ (v[0] | v[1]):
        return None
    return v[:-2]

def periodic_lanes(b):
    p = len(b)
    lanes = [[1] * p, b]
    for _ in range(p):
        a, c = lanes[-2:]
        lanes.append([a[(t+1)%p] ^ (a[t]|c[t]) for t in range(p)])
    return lanes

def controls():
    # Verify the shorter-period controls in physical, not moving, coordinates.
    seen = []
    for line in Path(__file__).with_name('square.txt').read_text().splitlines():
        if not line.startswith('cycle '):
            continue
        p, k, x = map(int, line.split()[1:])
        b = [(x >> t) & 1 for t in range(p)]
        assert k == next(j for j in range(1, p+1) if b[j:]+b[:j] == b)
        lanes = periodic_lanes(b)
        assert lanes[-2:] == lanes[:2]
        rows = [[lanes[(-j-t)%p][t] for j in range(p)] for t in range(p)]
        for t, row in enumerate(rows):
            assert rows[(t+1)%p] == [row[j-1] ^ (row[j] | row[(j+1)%p]) for j in range(p)]
        seen.append((p,k))
    assert seen == [(28,4), (36,3), (40,5)]
    print('physical torus controls (square side, least tip word period)', seen)
    raw = [0] * 31
    for p in range(1,31):
        raw[p] = (1 << p)-sum(raw[d] for d in range(1,p) if p%d==0)
    lines = Path(__file__).with_name('torus.txt').read_text().splitlines()
    assert len(lines) == 30
    for p,line in enumerate(lines,1):
        assert int(line.split()[3])*p == raw[p] and int(line.split()[5]) == 0
    print('primitive necklaces through 30', sum(raw[p]//p for p in range(1,31)))

def direct(x):
    n = len(x)
    a = w = x
    s = []
    for t in range(161):
        s.append(w[::-1]+[1])
        k = max(0, (13*t-49)//108)
        assert a[:2*k] == [0,1]*k
        a, w = ring(a), ring(w,1,False)
    b = [row[0] for row in s]
    # Reconstruct fixed depths. Compare the real cells, the incoming black
    # and the first three lanes of the continuation across the moving cut.
    A = [b, [1-x for x in b[1:]]]
    for j in range(2,86):
        u,v = A[-2:]
        A.append([v[i+1]^(u[i]|v[i]) for i in range(len(v)-1)])
    for t in range(70):
        assert [a[t] for a in A[:n+t+1]] == s[t]
        assert [A[n+t+i][t] for i in (1,2,3)] == [b[t],0,b[t]^b[t+1]]
        for q in range(1,25):
            end = 2*t+n+5*q+1
            if end+q < len(b):
                assert any(b[i]==b[i+q] for i in range(t,end+1))
        for j in range(min(n+t,12)):
            end = 2*(t+j+9*(j//2)+7)+n+13
            if end < len(b):
                assert {row[j] for row in s[t:end+1]} == {0,1}

def residual():
    a, used = [1], set()
    for t in range(1025):
        raw = 0
        for i,v in enumerate(a):
            raw = 2*raw+(v^(i%2))
        scale = 3*raw+2-t%2
        assert scale == (-1)**t*(3*value(a)+2*(-2)**t)
        assert scale not in used
        used.add(scale)
        a = ring(a)
    print('integer errors and non-repetition, ages 0..1024')

if __name__ == '__main__':
    for n in range(1,7):
        for x in product((0,1),repeat=n):
            direct(list(x))
    print('126 circular starts, 161 rows each, fixed and moving columns, deadlines')
    for n in range(1,11):
        for east in (False,True):
            images = 0
            for x in product((0,1),repeat=n+1):
                old = invert(list(x),east)
                if old is not None:
                    assert ring(old,1,east) == list(x)
                    images += 1
            assert images == 2**n
    print('inverse including rejected outputs for both seams, widths 1..10')
    residual()
    controls()
