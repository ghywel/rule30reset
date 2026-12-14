"""Carry the first jump's constraints through a second exact jump."""
from functools import cache
from itertools import product
from pins import compile_pins, solve, windows, P, EAST
from edge import graph, diagonal


@cache
def scanner(t):
    states,_=graph(t,diagonal)
    index={s:i for i,s in enumerate(states)}
    out=[]
    for d in states:
        flag=sum(v!=0 for v in d)%2
        out.append(tuple((index[diagonal(d,b^flag)],b^flag) for b in (0,1)))
    return out


def restrict(mu):
    """Every surviving triple can continue all the way to the west."""
    m=list(mu)
    for i in range(1,len(m)):
        m[i]&=EAST[m[i-1]]
    return m


def lift(mu,t):
    """Exact marginals after t ticks over the strings satisfying all mu."""
    m=restrict(mu)
    if not m[-1]:
        return []
    n=len(m)+2
    trans=scanner(t)
    live={(0,0)}
    ans=[0]*(n-2*t)
    for j in reversed(range(n)):
        mask=m[j] if j<len(m) else 255
        new=set()
        for state,pair in live:
            for b in (0,1):
                x=b+2*pair
                if (mask>>x)&1:
                    nxt,y=trans[state][b]
                    new.add((nxt,x&3))
                    if j<len(ans):
                        ans[j] |= 1<<y
        live=new
    assert live and all(ans)
    return ans


@cache
def free(a,b,c):
    return sum(1<<x for x in range(8)
               if all(v>>(x>>j&1)&1 for j,v in enumerate((a,b,c))))


def independent(pins):
    return list(map(free,pins,pins[1:],pins[2:]))


def local(row,n,t,w):
    table,_=compile_pins(t,w)
    m=[table[x] for x in windows(row,n,w)]
    m[-3] &= free(3,P[0][m[-2]],P[0][m[-1]])
    return m[:-2]


def skip(row,t):
    for _ in range(t):
        row ^= (row>>1)|(row>>2)
    return row


def check():
    for a,b in product(range(256),repeat=2):
        rows=[r for r in range(16) if a>>(r&7)&1 and b>>(r>>1)&1]
        result=[sum(1<<v for v in {skip(r,1)>>j&1 for r in rows}) for j in range(2)] if rows else []
        assert lift([a,b],1)==result
    for t in range(1,9):
        masks,_=compile_pins(t,2*t-1)
        lookup=[(skip(j,t)&1, P[0][masks[j]]==3) for j in range(0,len(masks),2)]
        for row in range(1<<(2*t+1)):
            base,ex=lookup[(row>>1)&(len(lookup)-1)]
            value=(row&1)^base^(ex and row>>(2*t-1)!=0)
            assert value==skip(row,t)&1
    print('Pair and exact completion checks passed',flush=True)


def experiment(w,t=8):
    row=1
    total=part=first=solo=joint=0
    example=None
    for age in range(272):
        if age>=256:
            n=2*age+1-2*t
            masks=local(row,n,t,w)
            pins=solve(masks)
            unlinked=lift(independent(pins),t)
            linked=lift(masks,t)
            truth=skip(row,t*2)
            total+=len(linked)
            part+=len(pins)
            first+=sum(x!=3 for x in pins)
            for j,(a,b) in enumerate(zip(unlinked,linked,strict=True)):
                assert b&a==b and b&(1<<(truth>>j&1))
                solo+=a!=3
                joint+=b!=3
                if example is None and a!=b:
                    example=(age,j+2*t-age,b-1)
        row=(row<<2)^((row<<1)|row)
    print(w,part,first,total,solo,joint,example,flush=True)


if __name__=='__main__':
    check()
    for w in (11,13,15):
        experiment(w)
