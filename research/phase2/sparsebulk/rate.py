"""Integer bounds on gate growth for the minimized strip graph."""
import sys
import networkx as nx
import scipy.sparse as sp
import numpy as np
from pathlib import Path

def image(G,v):
    return [(v[a] if a>=0 else 0)+(v[b] if b>=0 else 0) for a,b in G]

def rate(path):
    G=[tuple(map(int,l.split())) for l in Path(path).read_text().splitlines()]
    graph=nx.DiGraph()
    graph.add_nodes_from(range(len(G)))
    graph.add_edges_from((i,j) for i,row in enumerate(G) for j in row if j>=0)
    assert len(nx.descendants(graph,0))+1==len(G)
    recurrent=sorted((sorted(c) for c in nx.strongly_connected_components(graph)
                     if len(c)>1 or graph.has_edge(*([next(iter(c))]*2))),key=len,reverse=True)
    Q=10**8
    best=0
    for S in recurrent:
        d={j:i for i,j in enumerate(S)}
        g=[tuple(d.get(a,-1) for a in G[i]) for i in S]
        v=[1]*len(S)
        for j in range(4000):
            u=image(g,v)
            if j%32==0:
                low=min(Q*x//y for x,y in zip(u,v))
                high=max((Q*x+y-1)//y for x,y in zip(u,v))
                if high-low<=2:break
            v=[x+y for x,y in zip(u,v)]
        best=max(best,low)
    # Produce small positive upper weights on the full graph, including
    # transient states and any lower-entropy components.
    P=best//10**5+1
    A=sp.csr_matrix(([1.0 for r in G for a in r if a>=0],
        ([i for i,r in enumerate(G) for a in r if a>=0],[a for r in G for a in r if a>=0])),shape=(len(G),len(G)))
    h=sp.linalg.spsolve(sp.eye(len(G),format="csr")-(1000/P)*A,np.ones(len(G)))
    v=[int(round(x*100000)) for x in h]
    assert min(v)>0 and all(1000*x<=P*y for x,y in zip(image(G,v),v))
    for j in range(256):
        v=[max(100000,(1000*x+P-1)//P) for x in image(G,v)]
    assert min(v)>0 and all(1000*x<=P*y for x,y in zip(image(G,v),v))
    print(Path(path).name, 'scc',len(recurrent),'largest',len(recurrent[0]),'lower/1e8',best,'upper/1000',P,'v0/min',v[0],min(v),'iterations',j,flush=True)
    return v
if __name__=='__main__':
    for p in sys.argv[1:]:rate(p)
