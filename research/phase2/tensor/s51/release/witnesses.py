"""Release checks for the exterior reports. Evolve full finite rows on a large cone."""
from itertools import product


def f(l, c, r):
    return (30 >> (4*l + 2*c + r)) & 1


def forward(row, n):
    out = []
    for _ in range(n):
        i = len(row)//2
        out.append(row[i-2:i+2])
        row = [f(*x) for x in zip(row, row[1:], row[2:])]
    return out


def realize(centre, east):
    n = len(centre)
    e = [int(i in east) for i in range(1,n+4)]
    right = []
    for c in centre:
        right.append(e[0])
        e = [f(*x) for x in zip([c]+e,e,e[1:])]
    west, col = [], centre
    while len(col)>1:
        left = [y ^ (c|r) for c,r,y in zip(col,right,col[1:])]
        west.append(left[0])
        right, col = col, left
    row = west[::-1]+[centre[0]]+[int(i in east) for i in range(1,n)]
    four = forward(row,n-2)
    assert [c for l,w,c,e in four] == centre[:-2]
    return reports(four)


def reports(four):
    rep = [(2,l ^ (1-w)) if e else (1,w) for l,w,c,e in four]
    for t,(d,b) in enumerate(rep[:-2]):
        assert four[t][2] ^ four[t+d][2] == b
    return rep


def fits(rep, start, n, p):
    # Propagate Boolean colours on the undirected phase graph.
    graph = [[] for _ in range(p)]
    for t in range(start,start+n):
        jump, parity = rep[t]
        i,j = t%p, (t+jump)%p
        graph[i].append((j,parity))
        graph[j].append((i,parity))
    color = {}
    for i in range(p):
        if i in color:
            continue
        stack = [(i,0)]
        while stack:
            u,b = stack.pop()
            if u in color:
                if color[u] != b:
                    return False
                continue
            color[u] = b
            stack.extend((v,b^a) for v,a in graph[u])
    return True


def check():
    for l,w,c,e,r in product(range(2),repeat=5):
        y = f(w,c,e)
        z = f(f(l,w,c),y,f(c,e,r))
        assert (c ^ (z if e else y)) == ((l ^ (1-w)) if e else w)
    single = reports(forward([0]*304+[1]+[0]*304,301))
    counts = [sum(not fits(single,s,p+2,p) for s in range(200)) for p in range(1,9)]
    print('Seed failures', counts, sum(counts), 'of 1600')
    assert sum(counts)==1420
    for p in range(2,25):
        n = p if p%2 else p+1
        c = [int((t>0 and t%p==0) or (p%2 and t%p==p-2)) for t in range(6*p+10)]
        r = realize(c, [] if p%2 else [2])
        assert c[0]==0 and c[p]==1
        assert all(c[s]==c[s+p] and fits(r,s,n,p) for s in range(1,3*p+1))
        assert fits(r,0,n,p) and not fits(r,0,n+1,p)
        if p==2:
            print('Period two with a gain at lag two. First four (jump, parity)',r[:4])
            assert r[:4] == [(1,0),(2,0),(2,0),(1,1)]
        if p%2==0:
            z=realize([1]+[0]*(6*p+9),[])
            assert all(fits(z,s,2*p+4,p) for s in range(3*p+1))
    print('All 32 gates, optimality controls through p=24 and even white tails passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    check()
