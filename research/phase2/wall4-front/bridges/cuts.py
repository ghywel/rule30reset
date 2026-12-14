"""Cut bounds for exact adaptive probes. No simulated future enters the policy."""
from functools import lru_cache
from collections import Counter
from probes import pieces, trim, layers, minimum, pin, count, local, skip, brute
from adversary import lower
from itertools import product


@lru_cache(None)
def rectangles(a,b):
    """Maximal all-allowed rectangles of two crossing triple masks."""
    neighbours=[sum(1<<v for v in range(4) if
                    (a>>(u+4*(v&1)))&1 and (b>>((u>>1)+2*v))&1)
                for u in range(4)]
    pairs=set()
    for U in range(1,16):
        V=15
        for u in range(4):
            if (U>>u)&1:
                V &= neighbours[u]
        if V:
            U=sum(1<<u for u in range(4) if neighbours[u]&V==V)
            pairs.add((U,V))
    return tuple(sorted(pairs,key=lambda p:(p[0].bit_count()*p[1].bit_count()),reverse=True))


def cost(m):
    return sum(k if k is not None else core(sub) for a,b,sub,k in pieces(m))


@lru_cache(150000)
def core(m):
    g=layers(list(m))
    high=minimum(g)[0]
    low=max(lower(g),(count(m)-1).bit_length())
    assert low<=high
    if low==high:
        return high
    n=len(m)+2
    if n>=9:
        # Try cuts nearest the centre first. Each is optional.
        for j in sorted(range(3,n-2),key=lambda i:abs(2*i-n))[:4]:
            west,east=m[:j-2],m[j:]
            high=min(high,cost(west)+cost(east))
            if high==low:
                return high
            for U,V in rectangles(m[j-2],m[j-1]):
                a=list(west)
                b=list(east)
                a[-1]&=sum(3<<(2*u) for u in range(4) if (U>>u)&1)
                b[0]&=V*17
                lo=cost(tuple(trim(a)))+cost(tuple(trim(b)))
                low=max(low,lo)
                assert low<=high
                if low==high:
                    return high
    for _,j,a,b in options(m):
        if (count(a)-1).bit_length()+1>=high or cost(a)+1>=high:
            continue
        high=min(high,1+max(cost(a),cost(b)))
        if high==low:
            break
    return high


def options(m):
    out=[]
    for j in range(len(m)+2):
        a,b=pin(m,j,0),pin(m,j,1)
        if not a or not b:
            continue
        if count(a)<count(b):
            a,b=b,a
        out.append((count(a),j,a,b))
    return sorted(out)


def play(m,truth):
    """Run a worst-case optimal policy, prefer balanced branches then western sites."""
    used=0
    for a,b,sub,k in pieces(m):
        if k is not None:
            # One site or an indecomposable pair. Three allowed pair values
            # can take one or two queries depending on the answer.
            if b-a==1:
                used+=k
            else:
                i=min(a,len(m)-1)
                pairs={(x>>(a-i))&3 for x in range(8) if m[i]>>x&1}
                assert len(pairs)>=2
                used+=1+int(sum(z%2==(truth>>a&1) for z in pairs)>1)
            continue
        d=core(sub)
        if d==0:
            continue
        for _,j,x,y in options(sub):
            if cost(x)<d and cost(y)<d:
                answer=truth>>(a+j)&1
                used+=1+play(pin(sub,j,answer),truth>>a)
                break
        else:
            raise AssertionError('no optimal first position')
    return used


def check():
    blocks=(6,22,39,60,90,105,127,129,150,169,204,255)
    for length,pool in ((2,range(256)),(3,blocks),(7,(22,127))):
        for m in product(pool,repeat=length):
            t=tuple(trim(m))
            if t:
                rows=tuple(x for x in range(1<<(length+2))
                           if all((v>>((x>>j)&7))&1 for j,v in enumerate(m)))
                if length==7:
                    brute.cache_clear()
                assert cost(t)==brute(rows)
                if length<=3:
                    assert max(play(t,r) for r in rows)==cost(t)
    print('Explicit minimax and online controls passed',flush=True)


def run(w):
    row=1
    total=Counter()
    for age in range(320):
        if age>=64:
            n=2*age-15
            m=tuple(trim(local(row,n,8,w)))
            optimum=cost(m)
            total['worst']+=optimum
            if w!=9:
                used=play(m,skip(row,8))
                assert used<=optimum
                total['used']+=used
            if age%32==31:
                print(w,age,dict(total),core.cache_info().currsize,flush=True)
            if count.cache_info().currsize>100000:
                count.cache_clear()
        row=(row<<2)^((row<<1)|row)
    assert w==9 or total['worst']=={15:67,13:3353,11:31257}[w]


if __name__=='__main__':
    check()
    for w in (13,15,11,9):
        run(w)
