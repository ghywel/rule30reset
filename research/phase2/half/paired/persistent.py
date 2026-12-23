"""Can two permanently white histories fail to heal inside the band?
Find paired cycles with a westernmost *persistent* difference at j.
Distances 1 to j are allowed to differ, j+1 must be white in both.
"""
def signature(j,x):
    # Time is the fast coordinate. Use j+2 as the outermost west site.
    a,b=0,x
    for _ in range(j):
        a,b=b,(a>>1)^(a|b)
    c=(a>>1)^(a|b)
    return a&1,b&1,c&1

def scan(j):
    k=(j+1)//2
    N=1<<k
    groups=[[[],[]],[[],[]]]
    for x in range(2*N):
        near,white,far=signature(j,x)
        if not white:groups[far][near].append(x)
    # Bit mask per vertex for appending the two newest bits.
    g={}
    for low,high in groups:
        for u in low:
            for v in high:
                for a,b in ((u,v),(v,u)):
                    p=(a%N)*N+(b%N)
                    g[p]=g.get(p,0)|(1<<((a>>k)*2+(b>>k)))
    initial=len(g)
    # A periodic walk cannot visit a vertex without a predecessor or
    # successor. Remove only vertices with no predecessor first, then
    # those with no successor. Retain connecting paths, if any.
    def children(p):
        a,b=divmod(p,N)
        for s in range(4):
            if (g[p]>>s)&1:
                yield ((a>>1)+(s>>1)*(N//2))*N+(b>>1)+(s&1)*(N//2)
    live=set(g)
    while live:
        new=live.intersection(q for p in live for q in children(p))
        if new==live:break
        live=new
    while live:
        new={p for p in live if any(q in live for q in children(p))}
        if new==live:break
        live=new
    nxt={}
    for p in live:
        q=[z for z in children(p) if z in live]
        assert len(q)==1
        nxt[p]=q[0]
    assert set(nxt.values())==live
    lengths=[]
    while live:
        root=p=min(live)
        n=0
        while p in live:
            n+=1
            live.remove(p)
            p=nxt[p]
        assert root==p
        lengths.append(n)
    return initial,sorted(lengths)

if __name__=='__main__':
    print('distance, starting vertices, surviving cycle lengths')
    for j in range(1,23):
        count,cycles=scan(j)
        print(j,count,cycles,flush=True)
        assert cycles=={2:[1,1],4:[2],7:[2]*4,20:[4],22:[10]}.get(j,[])
