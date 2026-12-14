"""Optimal adaptive single-cell queries and certificates on the R179 tests."""
from functools import cache
from collections import Counter
from itertools import product
from links import (analyse, trim, layers, minimum, linear, local_laws, insert,
                   local, skip)


@cache
def letters(m):
    return tuple(i for i in range(8) if m>>i&1)


@cache
def fields(mask):
    words=letters(mask)
    return (len(set(x&1 for x in words))*len(set(x>>1 for x in words))==len(words),
            len(set(x&3 for x in words))*len(set(x>>2 for x in words))==len(words))


def blocks(m):
    """Exact factorisation at each cut with all crossing triples rectangular."""
    n=len(m)+2
    cut=[True]*(n+1)
    for j,mask in enumerate(m):
        left,right=fields(mask)
        cut[j+1] &= left
        cut[j+2] &= right
    a=0
    for b in range(1,n+1):
        if cut[b]:
            yield a,b
            a=b


def pieces(m):
    for a,b in blocks(m):
        if b-a<3:
            i=min(a,len(m)-1)
            words={x>>(a-i)&((1<<(b-a))-1) for x in letters(m[i])}
            yield a,b,(),(len(words)-1).bit_length()
        else:
            yield a,b,tuple(m[a:b-2]),None


def pin(m,j,b):
    out=list(m)
    i=min(j,len(m)-1)
    out[i] &= sum(1<<x for x in range(8) if (x>>(j-i)&1)==b)
    return tuple(trim(out))


@cache
def count(m):
    ways=[1,0,0,0]
    for layer in layers(list(m)):
        new=[0]*4
        for s,b,r in layer:
            new[r]+=ways[s]
        ways=new
    return sum(ways)


@cache
def adaptive(m):
    """Minimax cost for a nonempty trimmed interval. All variables are binary."""
    factors=list(pieces(m))
    if len(factors)>1:
        return sum(k if k is not None else adaptive(sub) for _,_,sub,k in factors)
    cost=minimum(layers(list(m)))[0]
    lower=(count(m)-1).bit_length()
    if cost==lower:
        return cost
    options=[]
    for j in range(len(m)+2):
        left,right=pin(m,j,0),pin(m,j,1)
        if not left or not right:
            continue
        if count(left)<count(right):
            left,right=right,left
        if (count(left)-1).bit_length()+1<cost:
            options.append((count(left),left,right))
    for _,a,b in sorted(options):
        if adaptive(a)+1>=cost:
            continue
        cost=min(cost,1+max(adaptive(a),adaptive(b)))
        if cost==lower:
            break
    return cost


@cache
def brute(rows):
    if len(rows)<=1:
        return 0
    best=len(rows)-1
    for j in range(max(rows).bit_length()):
        branches=[tuple(x for x in rows if (x>>j&1)==b) for b in (0,1)]
        if all(branches):
            best=min(best,1+max(map(brute,branches)))
    return best


def check():
    for size,pool in ((2,range(256)),(3,(6,22,39,60,90,105,127,129,150,169,204,255))):
        for m in product(pool,repeat=size):
            a=tuple(trim(m))
            if a:
                rows=tuple(x for x in range(1<<(size+2))
                           if all(k>>((x>>j)&7)&1 for j,k in enumerate(m)))
                assert adaptive(a)==brute(rows)
                assert len(rows)==count(a)
    print("Adaptive comparisons passed",flush=True)


def extra_equations(m,col):
    """A basis for global parity laws modulo sums of local parity laws."""
    basis={}
    for i,mask in enumerate(m):
        for f in local_laws(mask):
            insert(basis,f<<i)
    seen={}
    for j,c in enumerate(col):
        combo=1<<j
        while c:
            p=c.bit_length()-1
            if p not in seen:
                seen[p]=(c,combo)
                break
            x,f=seen[p]
            c ^= x
            combo ^= f
        if not c:
            size=len(basis)
            insert(basis,combo)
            if len(basis)>size:
                yield combo


def bits(x):
    return [j for j in range(x.bit_length()) if x>>j&1]


def experiment(w):
    row=1
    total=Counter()
    shortest=None
    pivot={9:(142,-25),11:(101,3),13:(262,247),15:(250,19)}
    example=None
    largest=0
    for age in range(320):
        if age>=64:
            start=8-age
            n=2*age-15
            m=tuple(trim(local(row,n,8,w)))
            p=analyse(list(m))
            truth=skip(row,8)&((1<<n)-1)
            probes=0
            for a,b,sub,k in pieces(m):
                largest=max(largest,b-a)
                if k is not None:
                    probes+=k
                    continue
                cost=adaptive(sub)
                probes+=cost
                fixed=minimum(layers(list(sub)))[0]
                if fixed>cost and (example is None or b-a<example[0]):
                    example=(b-a,age,start+a,sub,cost,fixed)
                if adaptive.cache_info().currsize>120000:
                    print('UNKNOWN remaining intervals',w,age,flush=True)
                    return
            assert (p['ways']-1).bit_length()<=probes<=p['best']
            total.update(worst=probes,saved=p['best']-probes,
                         improved=int(p['best']>probes))
            found=list(extra_equations(m,p['col']))
            assert len(found)==p['nonlocal_laws']
            for eq in found:
                loc=bits(eq)
                if shortest is None or loc[-1]-loc[0]<shortest[0]:
                    a,b=next((a,b) for a,b in blocks(m) if a<=loc[0]<b)
                    shortest=(loc[-1]-loc[0],age,[i+start for i in loc],
                              (truth&eq).bit_count()%2,a+start,b-1+start,m[a:b-2])
            if age==pivot[w][0]:
                j=pivot[w][1]-start
                a,b=next((a,b) for a,b in blocks(m) if a<=j<b)
                print('pivot',w,age,j+start,'observed',truth>>j&1,'block',a+start,b-1+start,
                      'masks',m[a:b-2],flush=True)
                for v in (0,1):
                    s=p['support'][2*j+v]
                    settled={i+start:0 if (s>>(2*i)&3)==1 else 1 for i,c in enumerate(p['col'])
                             if c and (s>>(2*i)&3)!=3 and i!=j}
                    assert len(settled)==p['extra'][2*j+v]
                    print('reading',v,'forces',settled)
        row=(row<<2)^((row<<1)|row)
    print('width',w,'adaptive',dict(total),'largest block',largest,'states',adaptive.cache_info().currsize,
          'saving example',example,'extra parity',shortest,flush=True)


if __name__=='__main__':
    check()
    adaptive.cache_clear()
    for width in (15,13,11,9):
        experiment(width)
