"""The only indefinitely repeatable middle of a healing 22-cell episode."""
from persistent import signature

N=2048
outputs=[signature(22,i)[1:] for i in range(2*N)]
def prev(p):
    u,v=divmod(p,N)
    for a in (2*u,2*u+1):
        for b in (2*v,2*v+1):
            if a!=b and outputs[a]==outputs[b]:
                assert a%N!=b%N
                yield (a%N)*N+b%N

def proof():
    # E[t] = possible starting vertices with exactly t ticks up to and
    # including the last difference. Equality is an absorbing condition.
    levels=[set(i*(N+1) for i in range(N))]
    for t in range(1,42):
        levels.append({s for p in levels[-1] for s in prev(p)})
    assert levels[36]==levels[41]
    print('Exact remaining durations 36..40, sizes',*[len(x) for x in levels[36:41]])
    live=set.union(*levels[36:41])
    print('Retain vertices with 0 through 9 prior steps',len(live),end='')
    for _ in range(9):
        live={s for s in live if live.intersection(prev(s))}
        print('',len(live),end='')
    print()
    assert len(live)==10
    u,v='0010011110','1111000100'
    assert u[5:]+u[:5]==v
    def at(t):
        a,b=[int((s*2)[t:t+11][::-1],2) for s in (u,v)]
        return a*N+b
    for i in range(10):
        assert at(i) in live and live.intersection(prev(at(i)))=={at((i-1)%10)}
    assert len({at(i) for i in range(10)})==10
    print('Only cycle',u,v,'paired discrepancies',''.join(str(int(a!=b)) for a,b in zip(u,v)))
    # All possible initial nine-cell prefixes at a leftmost black cell.
    for seed in range(1,512,2):
        x=seed
        rows=[]
        for _ in range(23):
            rows.append(x)
            x=((x<<2)^((x<<1)|x))&511
        assert rows[8]==rows[12]
        assert all(((rows[i]^rows[i+10])>>8)&1 for i in range(8,12))
    print('All 256 prefixes. At distance 8 from the tip, tick t+10 complements tick t for t >= 8.')
    print('At f=53207 duration <=',44+(53207-9)//2)
if __name__=='__main__':proof()
