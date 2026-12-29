"""Both intervals, and all phase comparisons as a control.
Single-seed first intervals use seed.py. At the final second interval use
the reported 64-cycle (conditional). Read tick zero from the low bit.
"""
from shared import inputs, check, column_rows, resets
from itertools import combinations
from collections import Counter

def wrap(label,lo,hi,q,t,p):
    assert q<1<<t and t in (2*p,4*p)
    r=column_rows(q,t//2,min(hi-lo,2*t+2))
    # All distinct phases. 2*t cells suffice: the q clock has least period t.
    assert any((q>>j ^ q>>(j+t//2))&1 for j in range(t//2))
    counters=[Counter(),Counter()]
    examples=[None,None]
    chosen=[[],[]]
    for s,v in combinations(range(t),2):
        u,w,x,y=r[s-1],r[v-1],r[s],r[v]
        assert x!=y
        data=check(u,w,x,y)
        for i in (0,1):
            if i and (v-s) not in (p,t-p):continue
            assert p>=1
            counters[i].update(data)
            counters[i]['pairs']+=1
            if data['register hit']:
                chosen[i].append((s,v))
                if examples[i] is None:
                    end=next(j for j,(a,b) in enumerate(zip(x,y)) if a!=b)
                    hit=list(resets(x[:end]))[0]
                    examples[i]=(s,v,'common',''.join(map(str,x[:end])),'reset',hit,
                        'old from white',''.join(map(str,u[:end+2])),''.join(map(str,w[:end+2])))
    print(label,lo,hi,'q-width',t,'P',p)
    for k,amt in enumerate(counters):
        print(('control','prescribed')[k],dict(amt),'examples',chosen[k][:4])
        if examples[k]:print('witness',*examples[k])
    return counters

def report():
    allrows=[[Counter(),Counter()] for _ in range(2)]
    # x(t)=d(c+1,t) has a complemented second half. Recover d(c-1).
    x=0xb6e14797491eb868
    assert x>>32 ^ (x&0xffffffff)==0xffffffff
    z=(x^(x>>1))&0xffffffff
    assert z.bit_count()%2==1
    print('last conditional source',hex(z))
    second=[(7,28,inputs[1][2],4),(28,399,inputs[2][2],8),
        (399,53207,0x28c3,16),(53207,58286,0x6f74,16),
        (1420878968,2107985254,z,32)]
    for e,(a,b,q) in enumerate(inputs):
        p=1<<e
        for k,data in enumerate([wrap('first',a,b,q,2*p,p),wrap('second',*second[e],p)]):
            for i,c in enumerate(data):allrows[k][i].update(c)
    for k,side in enumerate(allrows):
        for i,t in enumerate(side): print(('first','second')[k],('control','prescribed')[i],dict(t))

if __name__=='__main__':report()
