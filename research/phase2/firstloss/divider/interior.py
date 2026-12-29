"""Look for prescribed common resets anywhere, without requiring a permanent endpoint.
Both new and old arrays go west from the closing white. Old index r+2 parents new r.
"""
from itertools import product
from shared import inputs, column_rows
def runs(x):
    w=None
    for j,b in enumerate(x):
        if b:continue
        if w is not None and (j-w-1)%3==1:yield w,j
        w=j

def compare(u,v,x,y):
    assert len(u)==len(v)==len(x)+2==len(y)+2
    assert all(x[i]==u[i+2]^(u[i+1]|u[i]) and y[i]==v[i+2]^(v[i+1]|v[i]) for i in range(len(x)))
    left=set(runs(x))
    right=set(runs(y))
    shared=left & right
    both={a for a in shared if u[a[0]+2]!=v[a[0]+2]}
    # Scan each candidate suffix from east to west. At every truncation
    # the first-position theorem predicts the same first hit as a raw scan.
    found=set()
    for i,z in enumerate(x):
        if z or y[i] or u[i+2]==v[i+2]:continue
        black=None
        reset=None
        for j in range(i,len(x)):
            if x[j]!=y[j]:break
            if reset is None and x[j]==0:
                if j>i and (j-start-1)%3==1:reset=(start,j)
                start=j
            if black is None and u[j+2] and v[j+2]:black=j
            assert (black is None and reset is None) or (reset is not None and reset[1]==black)
            if reset:
                assert reset in shared
                # If the first white of the reset has equal shifted parents
                # a different farther-east endpoint may still certify it.
                found.add(reset)
            else:
                if u[j+2]==v[j+2]:
                    assert not u[j+2] and (j-start)%3==2
                    assert all(u[k+2]!=v[k+2] for k in range(max(i,j-2),j))
    assert both<=found<=shared
    first=lambda S:min((j for i,j in S),default=None)
    return first(left|right),first(shared),first(found)

def brute():
    def step(x):return tuple(a^(b|c) for a,b,c in zip(x[2:],x[1:],x))
    rows=[(u,step(u)) for u in product([0,1],repeat=9)]
    total=0
    for u,x in rows:
        for v,y in rows:
            if compare(u,v,x,y)[-1]!=None:total+=1
    print('raw length-9 pairs',len(rows)**2,'positive',total)

def sample():
    x=0xb6e14797491eb868
    z=(x^(x>>1))&0xffffffff
    second=[(7,28,inputs[1][2],4),(28,399,inputs[2][2],8),
        (399,53207,0x28c3,16),(53207,58286,0x6f74,16),
        (1420878968,2107985254,z,32)]
    for k in (0,1):
        total=[0]*4
        for e,(a,b,q) in enumerate(inputs):
            p=1<<e
            t=2*p
            if k:a,b,q,t=second[e]
            w=min(b-a,2048)
            r=column_rows(q,t//2,w+2)
            results=[compare(r[i-1],r[(i+p)%t-1],r[i][:-2],r[(i+p)%t][:-2])
                     for i in range(p if t==2*p else t)]
            counts=[len(results)]+[sum(v!=None for v in col) for col in zip(*results)]
            total=[x+y for x,y in zip(total,counts)]
            print(('first','second')[k],a,b,'width',w,'n/either/shared/detected',*counts,
                  'first detection distances',[v[-1] for v in results])
        print('total',*total)
if __name__=='__main__':brute();sample()
