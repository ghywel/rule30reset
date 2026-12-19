"""Minimal forbidden final-letter changes. Pure Python. Run with assertions."""
def step(x):
    return (x << 2) ^ ((x << 1) | x)

def east(x,c):
    return ((x << 1)|c) ^ (x|(x >> 1))

def launches(C,Y):
    assert len(C)==len(Y)
    for x in range(1<<len(C)):
        a=x
        for c,y in zip(C,Y):
            if c | (a & 1) != y: break
            a=east(a,c)
        else: yield x

def bits(a):
    return ''.join(map(str,a))

def pair_inverse(y):
    states={(b,c) for b in (0,1) for c in (0,1)}
    for d in y[::-1]:
        states={(d^(b|c),b) for b,c in states}
    return states

def report(C,Y,v):
    if C[v]: return
    z=Y[:v]+[1-Y[v]]
    for a in range(0,v+1):
        x=next(launches(C[a:v+1],z[a:]),None)
        if x is not None: break
    if not a: return
    assert next(launches(C[a-1:v+1],z[a-1:]),None) is None
    assert next(launches(C[a-1:v],z[a-1:v]),None) is not None
    # Every alternative is incompatible with its predecessor.
    n=0
    for e in launches(C[a:v+1],z[a:]):
        w=[e>>k&1 for k in range(v-a+1)]
        assert all(d!=C[a-1] or (d|b)!=Y[a-1] for d,b in pair_inverse(w))
        n+=1
    print(v,a,bits(C[a-1:v+1]),bits(z[a-1:]),n)

def run(n,driver=None):
    C=[];Y=[]
    r=1; x=0
    for t in range(n):
        c=(r>>t)&1 if driver is None else driver[t%len(driver)]
        C.append(c)
        Y.append(c|(x&1))
        if driver is None: assert (x&1)==((r>>(t+1))&1)
        report(C,Y,t)
        x=east(x,c);r=step(r)
    print('CY',bits(C),bits(Y))

if __name__=='__main__':
    assert pair_inverse([0,1,0]) == {(1,0),(1,1)}
    for d in (0,1):
        assert pair_inverse([d,0,1,0]) == {(1^d,1)}
    print('date cut driver forbidden-mask successful-suffix-launches')
    run(19)
    run(19,[0,1])
