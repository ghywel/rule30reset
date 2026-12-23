"""Exact observation horizon on paired histories with a common eventual tail.
Independent from threshold.cpp. A mask of 1 means even, 2 means odd, 3 both.
"""


def scan(m,table=False):
    k=(m+1)//2
    n=1<<k
    def edge(x):
        a,b=0,x
        for _ in range(m+1):
            a,b=b,(a>>1)^(a|b)
        return (a&1,b&1)
    outputs=[edge(i) for i in range(2*n)]
    def back(state):
        a,b=divmod(state,n)
        for i in (a*2,a*2+1):
            for j in (b*2,b*2+1):
                if i!=j and outputs[i]==outputs[j]:
                    assert i%n!=j%n
                    yield (i%n)*n+(j%n)
    # Enumerate all tails of each exact duration, collapsing by vertex
    # and parity. The first backward edge produces the last discrepancy.
    current={i*n+i:1 for i in range(n)}
    possible=current.copy()
    ticks=0
    while current:
        nexts={}
        for state,parities in current.items():
            for new in back(state):
                mask=3-parities if ((new^(new>>k))&1) and parities!=3 else parities
                nexts[new]=nexts.get(new,0)|mask
        current=nexts
        if not current: break
        ticks+=1
        assert ticks<=33
        for state,mask in current.items():
            possible[state]=possible.get(state,0)|mask
    if table:return possible,back
    # If h<=k, identify the two first h-bit messages by masking.
    for h in range(k+1):
        keep=((1<<h)-1)*(n+1)
        groups={}
        for state,mask in possible.items():
            u=state&keep
            groups[u]=groups.get(u,0)|mask
            if groups[u]==3:break
        else:return ticks,h,len(possible)
    # Given the same first k+t bits in two candidate pairs, the pair
    # at t is known. Parity ambiguity there propagates backwards along
    # every path of t common preceding steps, and only along those.
    active={state for state,v in possible.items() if v==3}
    h=k
    while active:
        active={new for state in active for new in back(state)}
        h+=1
        assert h<=ticks
    return ticks,h,len(possible)

if __name__=='__main__':
    print('band  max_duration  samples_for_parity  minimum_radius  vertices')
    for m in range(1,22):
        t,h,total=scan(m)
        print(m,t,h,max(0,2*h-1),total,flush=True)


def example():
    # Follow ambiguity for as long as possible, then take either exit.
    k,n=11,2048
    possible,back=scan(21,True)
    active={s for s,p in possible.items() if p==3}
    levels=[]
    while True:
        step={p:s for s in sorted(active) for p in back(s)}
        if not step:break
        levels.append(step)
        active=step
    common=min(active)
    def path(key,parity):
        a,b=divmod(key,n)
        if a==b:
            assert parity==0
            return [format(a,'011b')[::-1]]*2
        extra=parity^((a^b)&1)
        for i in [a>>1,(a+n)>>1]:
            for j in [b>>1,(b+n)>>1]:
                dest=i*n+j
                if (possible.get(dest,0)>>extra)&1 and key in back(dest):
                    return [str(bit&1)+s for bit,s in zip((a,b),path(dest,extra))]
        raise AssertionError
    x=y=''
    for step in reversed(levels):
        x+=str((common>>k)&1)
        y+=str(common&1)
        common=step[common]
    assert len(x)+k==27
    return [(x+a,y+b) for a,b in (path(common,i^((int(x,2)^int(y,2)).bit_count()%2)) for i in [0,1])]

def continuations(a,b,m):
    """All possible finite discrepancy words from a specified k-sample start."""
    possible,back=scan(m,True)
    k=(m+1)//2
    n=1<<k
    def tails(a,b):
        if a==b: return {''}
        bit=str((a^b)&1)
        result=set()
        for i in [a>>1,(a+n)>>1]:
            for j in [b>>1,(b+n)>>1]:
                nxt=i*n+j
                if nxt in possible and a*n+b in back(nxt):
                    result.update(bit+suffix for suffix in tails(i,j))
        return result
    return tails(a,b)
