"""Direct checks for the conditional and simultaneous-output constructions."""
from itertools import product


def evaluate(x,site):
    left,mid,right=(x.get(i) for i in range(site-1,site+2))
    if left is None or (1 not in (mid,right) and None in (mid,right)):
        return None
    return left^int(1 in (mid,right))


def advance(x,t):
    lo,hi=min(x),max(x)
    for _ in range(t):
        x={i:evaluate(x,i) for i in range(lo-1,hi+2)}
    return x


def groups():
    # Every unlisted initial bit remains free. A determined OR needs one
    # black or two whites even at a boundary.
    for k in range(1,10):
        for exponent in {k,1+2*((k-1)//3)+(k-1)%3}:
            t=(1<<exponent)-1
            for b in range(2):
                row={i:0 for i in range(-2*t-1,-1)}
                row[-1]=b
                row.update({i:1-i%2 for i in range(t)})
                y=advance(row,t)
                assert y[-1-t]==b and all(y[t-j]==1-b for j in range(1,k+1))
            if k>=7:
                t-=1
                for b,u in product(range(2),repeat=2):
                    tail=[b,0,1,1,u]+[0]*(k-5)
                    row={-j:v for j,v in enumerate(tail,1)}
                    row.update({i:1-i%2 for i in range(t+1)})
                    y=advance(row,t)
                    expected=[b,b,0,b]+[u,b*u,b]*k
                    assert [y[t-j] for j in range(1,k+1)]==expected[:k]
    print('Both stripe families passed, both clocks through k=9',flush=True)


def conditional():
    for m in range(1,9):
        rows=set()
        marker=set()
        for x in product(range(2),repeat=2*m+1):
            row=dict(enumerate(x))
            row[-1]=row[2*m+1]=0
            if all(evaluate(row,i)==0 for i in range(1,2*m,2)):
                rows.add(tuple(evaluate(row,i) for i in range(0,2*m+1,2)))
            row={-2:0,-1:0,3*m:x[-1],3*m+1:1,3*m+2:0}
            for j in range(m):
                row[3*j],row[3*j+1],row[3*j+2]=x[2*j],x[2*j+1],0
            if all(evaluate(row,i)==1 for i in range(3*m) if i%3!=1):
                y=[evaluate(row,i) for i in [-1,*range(1,3*m+2,3)]]
                assert y.count(0)==1 and y.index(0)==sum(x[::2])
                marker.add(tuple(y))
        assert len(marker)==m+2
        assert rows=={(0,)*(m+1)}|{(1,)+w for w in product(range(2),repeat=m)}
    print('Two one-tick families passed through m=8',flush=True)


if __name__=='__main__':
    conditional()
    groups()
