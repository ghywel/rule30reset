"""Exercise the two-bit equality theorem on the actual source readings.
j in this file is distance WEST from the white. Tick zero has a cyclic predecessor.
"""
from seed import inputs
from collections import Counter

def column_rows(q,p,g):
    t=2*p
    a=[0]*t
    b=[q>>j&1 for j in range(t)]
    columns=[a,b]
    for _ in range(2,g+1):
        a,b=b,[a[(j+1)%t]^(a[j]|b[j]) for j in range(t)]
        columns.append(b)
    return list(zip(*columns))

def resets(x):
    start=0
    assert x[0]==0
    for j in range(1,len(x)):
        if x[j]==0:
            if (j-start-1)%3==1:yield j,start
            start=j

def check(u,v,x,y):
    # u,v older, x,y newer. All four rows westward including distance zero.
    c=Counter()
    g=len(x)-1
    if u[1]==v[1]:return c
    c['incoming']=1
    common=next((k-1 for k,(a,b) in enumerate(zip(x,y)) if a!=b),g)
    c['matching pair of cells']=int(common>=2)
    hits=list(resets(x[:common+1]))
    assert hits==list(resets(y[:common+1]))
    sync=False
    black=False
    for k in range(2,min(g,common+2)+1):
        c['register comparisons']+=1
        z=(u[k],u[k]|u[k-1])==(v[k],v[k]|v[k-1])
        test=any(w<=k-2 for w,e in hits)
        assert z==test
        sync|=z
        black|=bool(u[k] and v[k])
        if not z:
            run=0
            while x[k-2-run]:run+=1
            assert (u[k]==v[k])==(run%3==2)
            assert not(u[k] and v[k])
            if u[k]==v[k]:
                assert all(u[r]!=v[r] for r in range(max(1,k-2),k))
    c['register hit']=int(sync)
    c['black hit']=int(black)
    c['reset in entire common part']=int(bool(hits))
    assert not black or sync
    return c

if __name__=='__main__':
    total=Counter()
    for e,(a,b,q) in enumerate(inputs):
        p=1<<e
        # The first difference has distance at most 2p-1, by the half-turn.
        rows=column_rows(q,p,min(b-a,2*p+2))
        c=Counter()
        indices=[]
        for i in range(p):
            part=check(rows[i-1],rows[i+p-1],rows[i],rows[i+p])
            c.update(part)
            if part['register hit']: indices.append(i)
        print('shared',a,b,dict(c),indices)
        total.update(c)
    print('combined',dict(total))
