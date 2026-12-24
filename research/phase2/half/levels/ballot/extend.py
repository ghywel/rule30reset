"""R416. Extend the frozen short-strip test in two ways. CPU only."""
from strip import step, scc, heights, product, gcd
from functools import lru_cache


@lru_cache(None)
def ballots(B):
    return [s for s in product((0,1),repeat=B) if all(2*sum(s[:i])>i for i in range(1,B+1))]


def retain(B,ban,pad,rows):
    n=len(ban)
    w=n+2*(B-2)+pad
    mask=((1<<n)-1)<<(B-2)
    color=int(ban[::-1],2)<<(B-2)
    def column(x):
        return ~(x^color)&mask
    def pre(x):
        u=[column(x)]
        for _ in range(B-2):
            x=step(w,0,0,x)
            u.append(column(x))
        return u
    def win(u):
        for p in ballots(B):
            m=mask
            for f,z in zip(p,u):
                m &= z if f else ~z
                if not m: break
            if m: return True
        return False
    ix={x:i for i,x in enumerate(rows)}
    a=[pre(x) for x in rows]
    edges=[]
    for i,x in enumerate(rows):
        succ=[]
        for y in {step(w,l,r,x) for l,r in product(range(2),repeat=2)}:
            j=ix.get(y)
            if j is None: continue
            u=a[i]+[a[j][-1]]
            if not (win(u) or win(u[::-1])): succ.append(j)
        edges.append(succ)
    comp,count=scc(edges)
    _,groups=heights(edges,comp,count)
    kept=set()
    for c,group in enumerate(groups):
        if len(group)<2: continue
        q=group[:1]
        d={q[0]:0}
        g=0
        for i in q:
            for j in edges[i]:
                if comp[j]!=c: continue
                if j not in d:
                    q.append(j)
                    d[j]=d[i]+1
                else: g=gcd(g,d[i]+1-d[j])
        fixed={}
        varied=0
        for i in q:
            varied |= rows[i]^fixed.setdefault(d[i]%g,rows[i])
        if w-varied.bit_count()<2: kept.update(rows[i] for i in q)
    return kept


def east(B,mask,kept,limit):
    cap=len(mask)+2*(B-2)
    for p in range(1,limit+1):
        if len(kept)>15000: break
        kept=retain(B,mask,p,[x+(z<<(cap+p-1)) for x in kept for z in (0,1)])
        if not kept: return set()
    return {x%(1<<cap) for x in kept}


def search(B,pad,limit=24,budget=300000):
    prev={'':set(range(1<<(2*(B-2))))}
    print('B',B,'padding',pad,flush=True)
    for w in range(1,limit+1):
        cur={}
        for lo in prev:
            for b in '01':
                ban=lo+b
                if ban[1:] not in prev: continue
                k=w+2*(B-2)-1
                rows=[x+(z<<k) for x in prev[lo] for z in (0,1)
                      if (x>>1)+(z<<(k-1)) in prev[ban[1:]]]
                kept=retain(B,ban,0,rows)
                if pad and kept: kept=east(B,ban,kept,pad)
                if kept: cur[ban]=kept
        total=sum(map(len,cur.values()))
        print(w,len(cur),total,max(map(len,cur.values()),default=0),*list(cur)[:5],flush=True)
        if not cur or total>budget: break
        prev=cur


if __name__=='__main__':
    search(4,8)
    search(6,0)
    search(6,4)
    search(8,0)
