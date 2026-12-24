"""Spatial bit zero is nearest the wall. All clocks are ordinary ticks."""
from itertools import combinations
from functools import lru_cache

def rot(x,n):
    return (x >> 1) | ((x&1) << (n-1))

def orbit(x,n,limit=None):
    t,rows={},[]
    while x not in t:
        if limit and len(rows)>=limit: return None
        t[x]=len(rows)
        rows.append(x)
        x=rot(x,n) ^ (x | ((x<<1) & ((1<<n)-1)) | (x>>(n-1)))
    return t[x],rows

def reps():
    for n,I in [(7,[0]),(15,[0,3]),(20,[0,10]),(8,[0]),(16,[0,1]),(16,[0,2]),(16,[0,8])]:
        yield n,sum(1<<i for i in I)

def rotations(x,n):
    y=x
    while True:
        yield y
        y=rot(y,n)
        if y==x:break

def triples():
    for n in range(22,27):
        a=b=c=0
        for i,j in combinations(range(1,n),2):
            x=1|(1<<i)|(1<<j)
            a+=1
            if x!=min(rotations(x,n)):continue
            b+=1
            o=orbit(x,n,256)
            if o and o[0]<=128 and len(o[1])-o[0]<=128:
                c+=1
                yield n,x
        print('three',n,'anchored/necklaces/short',a,b,c,flush=True)

def prefixes(m):
    # Suffix of the light cone at time t for the 2m-bit input. For each
    # new high bit the t-th reading toggles, leaving earlier readings intact.
    a=[(0,0)]
    for t in range(2*m):
        out=[]
        for x,e in a:
            y=x
            for _ in range(t):y=(y>>1)^(y|(y<<1))
            for v in ([0] if not t else [1] if t%2 or not e else [0,1]):
                out.append((x|(((y^v)&1)<<t),e if t%2 else v))
        a=out
    return a

def check(n,x):
    # Ordinary forward rows. Never truncate within the tested light cone.
    L=40
    N=196
    m=(1<<L)-1
    best,who,cnt=0,[],0
    for y in rotations(x,n):
        b=(y*((1<<(((N+n-1)//n)*n))//((1<<n)-1)))&~m
        for p,e in pref:
            z=b|p
            for t in range(N):
                if t%2:
                    if not z&1:break
                else:
                    if not (z&1 or (e==1 and t)): # white origin is allowed
                        if t:break
                    e=z&1
                z=(z>>1)^(z|(z<<1))
            else:t=N
            if t>best:best,who=t,[]
            if t==best:who.append((y,p))
            cnt+=1
    pre,rows=orbit(x,n)
    print(n,x,'pre/P',pre,len(rows)-pre,'cases',cnt,'maxG',best,'ties',len(who),'first',who[0],flush=True)
    return best,who

def strip(n,x,w):
    # pair of adjacent bulk columns prescribe that the first column on
    # their east side matches at each white time of the eastern bulk site.
    pre,rows=orbit(x,n)
    cyc=rows[pre:]
    m=(1<<w)-1
    @lru_cache(None)
    def succ(r,b):
        a=((r<<1)|b) ^ (r|(r>>1))
        return (a&m, (a ^ (1<<(w-1)))&m) if not (r>>(w-1)) else (a&m,)
    forced=0
    for pos in range(n):
        C=[(b>>pos)&1 for b in cyc]
        E=[(b>>((pos-1)%n))&1 for b in cyc]
        # Drop sinks, then sources. Every recurring segment must remain.
        A=[set(range(1<<w)) if c else set(range(e,1<<w,2)) for c,e in zip(C,E)]
        while True:
            total=sum(map(len,A))
            for i in reversed(range(len(C))):
                B=A[(i+1)%len(C)]
                A[i]={r for r in A[i] if any(s in B for s in succ(r,C[i]))}
            for i in range(len(C)):
                A[i].intersection_update(s for r in A[i-1] for s in succ(r,C[i-1]))
            if sum(map(len,A))==total:break
        assert all(A)
        if all(all((r&1)==e for r in B) for B,e in zip(A,E)):forced+=1
    return forced

if __name__=='__main__':
    pref=prefixes(20)
    assert len(pref)==6765
    for n,x in reps():
        check(n,x)
        print('forced cuts at widths 1,2,4,6,8,10',n,x,[strip(n,x,w) for w in (1,2,4,6,8,10)],flush=True)
    for n,x in triples():check(n,x)
