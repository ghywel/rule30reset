"""Exact analysis of a row specified by overlapping triple masks.
Western cell first (bit zero). No guesses or actual future enter analyse().
"""
from collections import Counter
from functools import cache
from itertools import product
from pins import solve, EAST, WEST
from compose_pins import local, skip


def trim(m):
    m=list(m)
    for j in range(1,len(m)):
        m[j] &= EAST[m[j-1]]
    if not m[-1]:
        return []
    for j in reversed(range(len(m)-1)):
        m[j] &= WEST[m[j+1]]
    return m


def layers(m):
    """After trim each arrow occurs on some accepted path."""
    live={0}
    out=[]
    for j,mask in enumerate([255,255]+m):
        layer=[]
        for s in sorted(live):
            for b in (0,1):
                x=s+4*b
                if mask>>x&1 and (j>=2 or m[0] & ((17 if j==1 else 85) <<
                       ((s>>1)+2*b if j==1 else b))):
                    layer.append((s,b,x>>1))
        out.append(tuple(layer))
        live={r for _,_,r in layer}
    return out


def insert(basis,x):
    while x:
        p=x.bit_length()-1
        if p not in basis:
            basis[p]=x
            return
        x ^= basis[p]


def linear(graph):
    """Path count, reference, difference span and supports of both literals."""
    n=len(graph)
    count=[1,0,0,0]
    ref={0:0}
    basis={}
    past=[0]*4
    support=[0]*(2*n)
    for j,layer in enumerate(graph):
        new,ways,seen={},[0]*4,[0]*4
        for s,b,r in layer:
            word=ref[s]|(b<<j)
            if r in new:
                insert(basis,new[r]^word)
            else:
                new[r]=word
            ways[r]+=count[s]
            seen[r] |= past[s]|(1<<(2*j+b))
            support[2*j+b] |= past[s]|(1<<(2*j+b))
        ref,count,past=new,ways,seen
    base=next(iter(ref.values()))
    for x in ref.values():
        insert(basis,x^base)
    future=[0]*4
    for j in reversed(range(n)):
        seen=[0]*4
        for s,b,r in graph[j]:
            seen[s] |= future[r]|(1<<(2*j+b))
            support[2*j+b] |= future[r]
        future=seen
    columns=[0]*n
    for i,y in enumerate(basis.values()):
        while y:
            z=y & -y
            columns[z.bit_length()-1] |= 1<<i
            y ^= z
    return sum(count),base,columns,basis,support


def classes(columns):
    groups={}
    for j,c in enumerate(columns):
        if c:
            groups.setdefault(c,[]).append(j)
    return list(groups.values())


@cache
def local_laws(mask):
    xs=[x for x in range(8) if mask>>x&1]
    return [f for f in range(1,8) if all(((xs[0]^x)&f).bit_count()%2==0 for x in xs)]


def local_rank(m):
    basis={}
    for j,mask in enumerate(m):
        for f in local_laws(mask):
            insert(basis,f<<j)
    return len(basis)


# A probe must distinguish all pairs of accepted words. The state is the set
# of pairs of different prefixes still indistinguishable by probes so far.
PAIRS=[(i,j) for i in range(4) for j in range(i+1,4)]
INDEX={p:1<<j for j,p in enumerate(PAIRS)}


@cache
def advance(layer,ambiguous,read):
    out=0
    for i,(s,b,r) in enumerate(layer):
        for u,c,v in layer[i+1:]:
            if read and b!=c:
                continue
            if s!=u and not (ambiguous & INDEX[s,u]):
                continue
            if r==v:
                return None  # suffix may be chosen identical
            out |= INDEX[min(r,v),max(r,v)]
    return out


def minimum(graph):
    dp={0:(0,0)}
    for j,layer in enumerate(graph):
        new={}
        for pairs,(cost,mask) in dp.items():
            for read in (0,1):
                nxt=advance(layer,pairs,read)
                if nxt is None:
                    continue
                trial=(cost+read,mask|(read<<j))
                if nxt not in new or new[nxt]>trial:
                    new[nxt]=trial
        dp=new
    return dp[0]


def certificate(graph,truth):
    """Minimum verifying coordinates once the answer is known."""
    dp={0:(0,0)}
    state=0
    for j,layer in enumerate(graph):
        target=truth>>j&1
        after=(state>>1)|(2*target)
        assert (state,target,after) in layer
        new={}
        for bad,(cost,mask) in dp.items():
            for read in (0,1):
                nxt=0
                for s,b,r in layer:
                    if read and b!=target:
                        continue
                    if (bad>>s&1) or (s==state and b!=target):
                        nxt |= 1<<r
                if nxt>>after&1:
                    continue
                trial=(cost+read,mask|(read<<j))
                if nxt not in new or new[nxt]>trial:
                    new[nxt]=trial
        state,dp=after,new
    return dp[0]


def analyse(m):
    kept=trim(m)
    if not kept:
        return None
    graph=layers(kept)
    n=len(graph)
    ways,base,col,basis,support=linear(graph)
    groups=classes(col)
    u=sum(map(len,groups))
    extra=[u+n-lits.bit_count()-1 if lits else -1 for lits in support]
    best,where=minimum(graph)
    assert (ways-1).bit_length()<=best<=len(basis)<=len(groups)<=u
    assert all(extra[2*j+b]>=0 for j,c in enumerate(col) if c for b in range(2))
    return dict(n=n,ways=ways,base=base,col=col,groups=groups,u=u,rank=len(basis),
                best=best,where=where,support=support,extra=extra,graph=graph,
                nonlocal_laws=n-len(basis)-local_rank(kept))


def brute(m):
    n=len(m)+2
    rows=[x for x in range(1<<n) if all(a>>((x>>j)&7)&1 for j,a in enumerate(m))]
    p=analyse(m)
    if not rows:
        assert p is None
        return
    assert len(rows)==p['ways'] and p['base'] in rows
    spans={0}
    for x in rows:
        spans |= {u^(x^rows[0]) for u in spans}
    sig=[sum(((x^rows[0])>>j&1)<<i for i,x in enumerate(rows)) for j in range(n)]
    assert 1<<p['rank']==len(spans) and classes(sig)==p['groups']
    for j in range(2*n):
        seen=0
        for x in rows:
            if (x>>(j//2)&1)==j%2:
                for k in range(n):
                    seen |= 1<<(2*k+(x>>k&1))
        assert seen==p['support'][j]
    subsets=sorted(range(1<<n),key=int.bit_count)
    k=next(a for a in subsets if len({x&a for x in rows})==len(rows))
    assert (k.bit_count(),k)==(p['best'],p['where'])
    for x in (rows[0],rows[-1]):
        w=next(a for a in subsets if sum((x^r)&a==0 for r in rows)==1)
        assert (w.bit_count(),w)==certificate(p['graph'],x)


def test():
    for a,b in product(range(256),repeat=2):
        brute([a,b])
    for m in product((6,22,39,60,90,105,127,129,150,169,204,255),repeat=3):
        brute(m)
    print('Brute comparisons passed',flush=True)


def seed(w):
    row=1
    counts=Counter()
    peaks={}
    def record(name,value,site):
        if name not in peaks or peaks[name][0]<value:
            peaks[name]=(value,age,site+8-age)
    for age in range(320):
        if age>=64:
            n=2*age-15
            m=local(row,n,8,w)
            p=analyse(m)
            truth=skip(row,8)&((1<<n)-1)
            assert all(a>>((truth>>j)&7)&1 for j,a in enumerate(m))
            cert,cm=certificate(p['graph'],truth)
            assert cert<=p['best']
            counts.update({k:p[k] for k in ('n','u','rank','best','nonlocal_laws')})
            counts.update(groups=len(p['groups']),floor=(p['ways']-1).bit_length(),cert=cert,
                          affine=int(p['ways']==1<<p['rank']))
            record('extra vs rank',p['rank']-p['best'],0)
            for group in p['groups']:
                lo=group[0]
                ones=sum(truth>>j&1 for j in group)
                opposite=ones*(len(group)-ones)
                counts.update(opposite=opposite,equal=len(group)*(len(group)-1)//2-opposite)
                record('group',len(group),lo)
                record('distance',group[-1]-lo,lo)
                for j in group:
                    v=truth>>j&1
                    a,b=p['extra'][2*j:2*j+2]
                    record('worst',min(a,b),j)
                    record('possible',max(a,b),j)
                    record('real',(a,b)[v],j)
                    counts.update(real=(a,b)[v],asymmetric=int(a!=b),
                                  nonpair=int(max(a,b)>len(group)-1))
        row=(row<<2)^((row<<1)|row)
    print('width',w,dict(counts),peaks,flush=True)


if __name__=='__main__':
    test()
    for w in (9,11,13,15):
        seed(w)
