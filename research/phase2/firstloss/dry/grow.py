"""Lift a paired recurrent graph by a single wheel on each copy."""
import networkx as nx
from local import dry,edge
import sys
def lift(states,w):
    m=1<<(w-2)
    g=nx.DiGraph()
    for i,j in states:
        for a in (i,i+m//2):
            for c in (j,j+m//2):
                for b in (0,1):
                    z=edge(a+m*c,b,w)
                    x,y=dry(a,b,w),dry(c,1-b,w)
                    g.add_edge((a,c),(z%m,z//m),b=b,both=int(x and y),total=int(x)+int(y),left=int(x))
    out=set()
    for s in nx.strongly_connected_components(g):
        i,j=next(iter(s))
        if (j,i) in s and (len(s)>1 or g.has_edge((i,j),(i,j))):out.update(s)
    return g.subgraph(out).copy()
def result(g,w):
    print('width',w,'vertices',len(g),'edges',len(g.edges),flush=True)
    h=[[(v,a['both'],a['total'],a['left']) for v,a in g[u].items()] for u in g]
    ids={q:i for i,q in enumerate(g)}
    h=[[(ids[v],x,y,z)for v,x,y,z in row] for row in h]
    near={v for row in h for v,x,y,z in row if x}
    for j in range(1,20):
        if any(x for i in near for v,x,y,z in h[i]):break
        near={v for i in near for v,x,y,z in h[i]}
    print(' min dist',j,flush=True)
    for idx in (1,2,3):
        f=[0]*len(h)
        vs=[]
        for i in range(120):
            f=[max(f[t[0]]+t[idx] for t in row) for row in h]
            vs.append(max(f))
        print(' ',idx,vs[0:10],vs[-1],flush=True)
if __name__=='__main__':
    g=[(0,0)]
    for w in range(3,int(sys.argv[1])+1):
        g=lift(g,w)
        if w>=6:result(g,w)
