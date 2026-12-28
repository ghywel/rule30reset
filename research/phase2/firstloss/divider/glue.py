"""Test R435's two histories from unknown starts. Then splice them around a white.
Time 0 reads from the low bit. Positions increase eastwards in the right-hand rows.
The white itself has index 0 locally. No claim about a rooted western edge.
"""
from pulses import dry

def right(first,w):
    n=len(first)
    cols=[[0]*n,first]
    while len(cols)<=w:
        x,y=cols[-2:]
        z=[0]*n
        j=y.index(1)
        for t in range(j,j+n):
            z[(t+1)%n]=x[t%n]^(y[t%n]|z[t%n])
        assert all(z[(t+1)%n]==x[t]^(y[t]|z[t]) for t in range(n))
        assert any(z)
        cols.append(z)
    return cols

def rows(cols,t):
    return ''.join(str(x[t]) for x in cols)

def dry_row(r):
    return all(len(z)%3!=1 for z in r.split('0')[:-1])

W=32
h0=list(map(int,'0000110100101110'))
c0=h0+[x^1 for x in h0]
pattern=[[c0[(13+i*16+j)%32] for j in range(32)] for i in (0,1)]
goal=['011000000111110011000111111000000','001110111111111000111011011100000']
assert all(dry_row(r) for r in goal)

def force(i,H):
    """Certify all sites known at tick zero, all black somewhere in [-H,0]."""
    u=[0,pattern[i][-H%32]]+[None]*(W-1)
    seen=[x==1 for x in u]
    for t in range(-H,0):
        v=[0,pattern[i][(t+1)%32]]
        for a,b,c in zip(u,u[1:],u[2:]):
            z=1 if b==1 or c==1 else (0 if b==c==0 else None)
            v.append(None if a is None or z is None else a^z)
        u=v
        seen=[y or x==1 for y,x in zip(seen,u)]
    return all(seen[1:]) and u==list(map(int,goal[i]))

def history():
    for i in (0,1):
        cols=right(pattern[i],W)
        assert rows(cols,0)==goal[i]
    H=[next(h for h in range(2049) if force(i,h)) for i in (0,1)]
    print("east window",W,"history lengths in steps",H,"certified rows",*goal)
    return max(H)

def glue(p,m,H,x,y,i,j,delta):
    # Build c backwards and forwards at 0 and p, c(t+2p)=c(t) xor delta.
    # q(t)=c(t) xor c(t+1) always has period 2p. Each phase gets one witness block.
    assert p>=2*m+H+2 and dry(x,m) and dry(y,m)
    c=[None]*(2*p)
    def put(t,v):
        a,b=divmod(t,2*p)
        v^=(a%2)*delta
        assert c[b] in (None,v)
        c[b]=v
    for start,bit,key,word in [(0,0,i,x),(p,1,j,y)]:
        for t in range(-H,1):put(start+t,pattern[key][t%32])
        u=c[start]
        for k,v in enumerate([(word>>k)&1 for k in range(m)]+[bit]*m+[bit^1]):
            u^=v
            put(start+1+k,u)
    c=[v or 0 for v in c]
    c=c+[v^delta for v in c]
    q=[v^w for v,w in zip(c,c[1:]+c[:1])]
    assert q[:2*p]==q[2*p:] and q[:p]!=q[p:2*p] and sum(q[:2*p])%2==delta
    rightcols=right(c,W)
    west=[[0]*(4*p),q]
    for k in range(2,2*m+1):
        a,b=west[-2:]
        z=[v^(w|u) for v,w,u in zip(a[1:]+a[:1],a,b)]
        assert any(z)
        west.append(z)
    for u,key,word in [(0,i,x),(p,j,y),(2*p,i^delta,x),(3*p,j^delta,y)]:
        assert rows(rightcols,u)==goal[key]
        assert sum(q[u+k]<<k for k in range(m))==word
        # Both reads must start at the known white. An incomplete black run at
        # the far west has no leading zero and cannot count as a closed reset.
        assert dry_row(rows(west,u)) and dry_row(rows(rightcols,u))
        assert all(len(w)%3!=1 for w in (rows(west,u)[::-1]+rows(rightcols,u)[1:]).split('0')[1:-1])

if __name__=='__main__':
    H=history()
    for m in (3,6,9,16,38,100):
        p=1<<(2*m+H+1).bit_length()
        # A reproducible sample of nontrivial dry words, not an exhaustion.
        pool=[0]
        for n in range(1,m+1):
            pool=sorted(t for q in pool for t in (q,q+(1<<(n-1))) if dry(t,n))[-24:]
        for x,y in zip(pool,pool[::-1]):
            for z in range(8):glue(p,m,H,x,y,z&1,(z>>1)&1,z>>2)
        print('m',m,'P',p,'cases',len(pool)*8)
