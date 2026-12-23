"""Uniform-phase, uniform finite suffix, with a certified periodic west."""
from fractions import Fraction
from collections import Counter
import sys
from collections import namedtuple

def counts(p,b,m):
    # Slot i = distance i-1 west of f. Slot zero is the child.
    # Pin from slot m+1 westwards. A wheel supporting both children
    # supplies the whole necessary west by inverse iteration.
    def at(x,t):return (x>>(t%p))&1
    def nextbit(x):return (x>>1)|((x&1)<<(p-1))
    c=0
    for i in range(p-1):c|=(at(c,i)^at(b,i))<<(i+1)
    assert c^nextbit(c)==b
    if c.bit_count()>p//2:c^=(1<<p)-1
    assert 2*c.bit_count()<p
    w=[c,0,b]
    while len(w)<m+3:w.append(nextbit(w[-2])^(w[-1]|w[-2]))
    assert all(w[2:m+2])
    size=1<<(m+1)
    # Universal horizon after all unresolved predecessors are settled.
    # One period per site suffices as each nearer-west driver has a 1.
    # At a common final phase the child is the only free bit.
    target=[at(c,0)^(x&1)^1 for x in range(size)]
    masks=[(at(w[m+1],t)<<(m+1))|(at(w[m+2],t)<<(m+2)) for t in range(p)]
    # Compare the forecasts to the dynamical basins for every phase.
    low=0
    for time in range((m+1)*p-1,-1,-1):
        j=time%p
        a=masks[j]
        target=[target[(((r>>2)^(r|(r>>1)))&(size-1))] for r in range(a,a+size)]
        if time<p:
            low+=sum(target)
            if m<=4:
                # Number of suffixes whose selected wheel has zero here.
                zeroes=sum(target) if not at(c,j) else size-sum(target)
                if m==1:expected=1
                if m==2:expected=5
                if m==3:expected=13-4*at(b,j)
                if m==4:
                    i=j
                    while not at(b,i):i+=1
                    start=i
                    while at(b,i):i+=1
                    odd=(i-start)%2
                    expected=13-4*at(b,j)+16*(1-odd)
                    opposite=1-at(w[4],j)
                    assert all(target[16*opposite+v]==(odd==at(c,j)) for v in range(16))
                assert zeroes==expected
    return low,size*p

if __name__=='__main__':
    with open(sys.argv[1]) as f:
        X=namedtuple('X',f.readline())
        data=[X(*map(int,s.split())) for s in f]
    for p in (16,32):
        rows=[x for x in data if ((p==16 and x.mode==1 and x.rot==0) or
                (p==32 and x.mode==2 and x.gap==1500)) and x.chosen.bit_count()!=p//2]
        for m in (1,2,3,4,5):
            outcomes=[]
            for x in rows:
                low,total=counts(p,x.b,m)
                d=abs(x.chosen.bit_count()-p//2)
                outcomes.append((low,total,d,x.b))
                if m<=3:assert (low-total//2)*8==d*(total//p)*(-4,2,5)[m-1]
            print(p,m,'low',sum(t[0] for t in outcomes),'of',sum(t[1] for t in outcomes),
                  'fork signs',sorted(Counter((a>s//2)-(a<s//2) for a,s,_,_ in outcomes).items()),
                  'weakest',min(outcomes), 'ratios',len(set(Fraction(a-s//2,d) for a,s,d,b in outcomes)),flush=True)
    assert counts(8,0x17,4)==(106,256) and counts(8,0x2b,4)==(170,256)
    for p,b in [(8,0x17),(8,0x2b),(16,0x28c3),(16,0x6f74)]:
        print(p,hex(b),'low counts by m',*[counts(p,b,m) for m in range(1,6)])
