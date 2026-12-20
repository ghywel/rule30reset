"""Can a wrong trial centre survive the one-row test in a recurrent strip?"""
import itertools
import networkx as nx
import sys

def graph(period, radius):
    g=nx.DiGraph()
    mask=(1<<radius)-1
    for t,a in enumerate(period):
        for w in range(mask+1):
            e=w&1
            for pair in ([1,2,3] if e else [3]):
                d,h=pair//2,pair%2
                c=int(a)^d
                for y in [0,1]:
                    v=(((w<<1)|c)^(w|((w|(y<<radius))>>1)))&mask
                    for j in ([h^d] if e else [0,1]):
                        nxt=2*h+j
                        if (v&1) or nxt==3:
                            g.add_edge((t,w,pair),((t+1)%len(period),v,nxt))
    return g

def test(period,radius):
    g=graph(period,radius)
    best=0
    for comp in nx.strongly_connected_components(g):
        if len(comp)==1 and not g.has_edge(*list(comp)*2):
            continue
        # If each length determines just one E from each start in this SCC,
        # every infinite path there has a periodic eastern trace.
        color={x:x[1]&1 for x in comp}
        while True:
            ids={}
            new={}
            for u in comp:
                labels={color[v] for v in g[u] if v in comp}
                if len(labels)>1:
                    return 'branch'
                new[u]=ids.setdefault((color[u],next(iter(labels))),len(ids))
            if len(ids)==len(set(color.values())):
                break
            color=new
        best=max(best,len(ids))
    return 'periodic' if best else 'empty'

def primitive(n):
    for z in itertools.product('01',repeat=n):
        u=''.join(z)
        if all(u<u[i:]+u[:i] for i in range(1,n)):
            yield u

if __name__=='__main__':
    top,radius=map(int,sys.argv[1:])
    for n in range(1,top+1):
        for p in primitive(n):
            print(p,test(p,radius),flush=True)
