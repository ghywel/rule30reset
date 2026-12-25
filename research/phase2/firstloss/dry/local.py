"""Paired temporal graph. Bits 3..w on both halves, with the driver chosen per step."""
import networkx as nx
import sys
def step(q,b,w):
    x=4|b*2|(q<<3)
    z=((x<<2)^(x|(x<<1)))>>3
    return z%(1<<(w-2))
def edge(q,b,w):
    m=1<<(w-2)
    return step(q%m,b,w)+m*step(q//m,1-b,w)
def dry(q,b,w):
    z=(q<<3)|4|(2*b)
    return not any(len(r)%3==1 for r in format(z,'0%db'%(w+1)).split('0')[1:])
def test(w):
    m=1<<(w-2)
    g=nx.DiGraph()
    for i in range(m*m):
        for b in (0,1):
            g.add_edge(i,edge(i,b,w),b=b,m=dry(i%m,b,w) and dry(i//m,1-b,w))
    for s in nx.strongly_connected_components(g):
        if len(s)==1:continue
        x=next(iter(s))
        anti=(x//m+(x%m)*m in s)
        marks=[(u,v) for u in s for v in g[u] if v in s and g[u][v]['m']]
        adj=[(u,v,z) for u,v in marks for z in g[v] if z in s and g[v][z]['m']]
        print('width',w,'SCC',len(s),'swap',anti,'marks',len(marks),'adj',len(adj),flush=True)
        if not marks:continue
        f={x:0 for x in s}
        for t in range(100):
            f={x:max(f[v]+g[x][v]['m'] for v in g[x] if v in s) for x in s}
        print(' in 100 pairs',max(f.values()),flush=True)
if __name__=='__main__':
    for w in range(5,int(sys.argv[1])+1):test(w)
