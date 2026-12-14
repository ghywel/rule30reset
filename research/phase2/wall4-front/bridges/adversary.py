"""R182. Disjoint alternative rows give a lower bound even for adaptive probes."""
from collections import Counter
from functools import cache
from probes import (pieces, trim, layers, minimum, adaptive, check, pin, count,
                    experiment, local, skip, extra_equations, analyse, bits, product)
import probes


@cache
def choices(layer,state,alts):
    """Track one base history and several disjoint alternative change sets.
    A merged alternative may always follow the base from now on.
    """
    table={(s,b):r for s,b,r in layer}
    out=set()
    for b in range(2):
        if (state,b) not in table:
            continue
        nxt=table[state,b]
        # No alternative differs now, one old one does, or one new one does.
        for who in (None,*alts,state):
            new=[]
            for s in alts+((state,) if who==state else ()):
                r=table.get((s,b^(s==who)))
                if r is None:
                    break
                if r!=nxt:
                    new.append(r)
            else:
                assert len(set(new))==len(new)
                out.add((nxt,tuple(sorted(new)),int(who==state)))
    return tuple(out)


def lower(g):
    live={(0,()):0}
    for layer in g:
        new={}
        for (s,alts),k in live.items():
            for u,v,gain in choices(layer,s,alts):
                new[u,v]=max(new.get((u,v),0),k+gain)
        live=new
    return max(live.values())


def direct(rows):
    best=0
    for r in rows:
        dp={0:0}
        for y in rows:
            if y==r:
                continue
            d=y^r
            for x,v in list(dp.items()):
                if not x&d:
                    dp[x|d]=max(dp.get(x|d,0),v+1)
        best=max(best,max(dp.values()))
    return best


@cache
def minimax(m):
    factors=list(pieces(m))
    if len(factors)>1:
        return sum(k if k is not None else minimax(sub) for _,_,sub,k in factors)
    g=layers(list(m))
    hi=minimum(g)[0]
    lo=max(lower(g),(count(m)-1).bit_length())
    assert lo<=hi
    if lo==hi:
        return hi
    options=[]
    for j in range(len(m)+2):
        left,right=pin(m,j,0),pin(m,j,1)
        if not left or not right:
            continue
        if count(left)<count(right):
            left,right=right,left
        if (count(left)-1).bit_length()+1<hi:
            options.append((count(left),left,right))
    for _,a,b in sorted(options):
        if minimax(a)+1>=hi:
            continue
        hi=min(hi,1+max(minimax(a),minimax(b)))
        if hi==lo:
            break
    return hi


def validations():
    for size,pool in ((2,range(256)),(3,(6,22,39,60,90,105,127,129,150,169,204,255))):
        for m in product(pool,repeat=size):
            a=trim(m)
            if not a:
                continue
            rows=tuple(x for x in range(1<<(size+2))
                       if all(k>>((x>>j)&7)&1 for j,k in enumerate(m)))
            assert direct(rows)==lower(layers(a))
    probes.adaptive=minimax
    probes.check()
    print("Disjoint changes passed",flush=True)


def run(w):
    row=1
    frequencies=Counter()
    spans=Counter()
    eqs=0
    example=None
    for age in range(320):
        if age>=64:
            n=2*age-15
            m=tuple(trim(local(row,n,8,w)))
            truth=skip(row,8)&((1<<n)-1)
            p=analyse(list(m))
            for a,b,sub,k in pieces(m):
                spans[b-a]+=1
                frequencies[(sub,k)]+=1
            found=list(extra_equations(m,p['col']))
            assert len(found)==p['nonlocal_laws']
            eqs+=len(found)
            for eq in found:
                loc=bits(eq)
                if example is None or loc[-1]-loc[0]<example[0]:
                    start=8-age
                    a,b=next((a,b) for a,b,_,_ in pieces(m) if a<=loc[0]<b)
                    example=(loc[-1]-loc[0],age,[i+start for i in loc],
                             (truth&eq).bit_count()%2,a+start,b-1+start,m[a:b-2])
        row=(row<<2)^((row<<1)|row)
    print('width',w,'independent factors',sum(spans.values()),'lengths',dict(sorted(spans.items())),
          'extra equations',eqs,example,flush=True)
    total=Counter()
    bysize=Counter()
    maxstates=0
    for (m,k),number in sorted(frequencies.items(),key=lambda item:len(item[0][0])):
        if k is None:
            graph=layers(list(m))
            fixed=minimum(graph)[0]
            lo=lower(graph)
            cost=minimax(m)
            maxstates=max(maxstates,minimax.cache_info().currsize)
            if minimax.cache_info().currsize>30000:
                # Reuse work within each factor. Discard the memo between factors.
                minimax.cache_clear()
                count.cache_clear()
        else:
            lo=cost=fixed=k
        assert lo<=cost<=fixed
        total.update(worst=number*cost,lower=number*lo,fixed=number*fixed,
                     improved=number*(cost<fixed),loose=number*(lo<cost))
        if cost<fixed:
            bysize[len(m)+2]+=number
    print('adaptive',w,dict(total),'improved sizes',dict(bysize),'cache peak',maxstates,flush=True)
    minimax.cache_clear()
    count.cache_clear()


if __name__=='__main__':
    validations()
    for w in (13,15,11,9):
        run(w)
