"""Extract two return paths, then verify them without any SCC data."""
import networkx as nx
from itertools import product
def step(r,j,b):
    if b:return 0 if r==1 else (j+1)%3 if r==3 else min(5,j+1)
    return None if j in (1,4) else 0

def extract(r,mask):
    g={q:[(str(b),step(r,q,b)) for b in (0,1) if step(r,q,b)!=None] for q in range(r)}
    for dry in mask[1:]:
        h={}
        m=r if dry=='1' else 1
        for q,k,j in product(g,range(3),range(m)):
            es=[]
            for word,v in g[q]:
                x=int(word[-1]); b=x^(k>0)
                z=step(m,j,b)
                if z!=None:es.append((word+str(b),(v,2 if x else int(k==2),z)))
            h[q,k,j]=es
        G=nx.DiGraph((u,v) for u,arcs in h.items() for _,v in arcs)
        part={}
        for c in nx.strongly_connected_components(G):
            if any(sum(v in c for _,v in h[u])==2 for u in c):
                part.update({u:len(part) for u in c})
        remap={u:i for i,u in enumerate(part)}
        g={remap[u]:[(word,remap[v]) for word,v in h[u] if part.get(v)==p] for u,p in part.items()}
    G=nx.DiGraph((u,v) for u,arcs in g.items() for _,v in arcs)
    def pair(u):
        for label,v in g[u]:
            path=nx.shortest_path(G,v,u)
            yield label[0]+''.join(next(z[0] for z,b in g[a] if b==t) for a,t in zip(path,path[1:]))
    return min((tuple(pair(u)) for u in g if len(g[u])==2),key=lambda x:(sum(map(len,x)),x))

def check(r,mask,x,y):
    # The two different tiles xy and yx have the same length.
    assert x+y!=y+x
    a,b=x+y,y+x
    # Enough copies to cover the backward cone of a whole tile and both
    # of its neighbours. Check all joins, with no reliance on graph ranks.
    n=2+(2*(len(mask)-1)+len(a)-1)//len(a)
    for tup in product((a,b),repeat=n):
        z=''.join(tup)
        for hit in mask:
            if hit=='1':
                assert '0' in z[-len(a):]
                for gap in z.split('0')[1:-1]:
                    assert (len(gap)%3!=1 if r==3 else len(gap) not in (1,4))
            z=''.join(str(int(t)^(int(s)|int(u))) for u,s,t in zip(z,z[1:],z[2:]))
    print(r,mask,x,y,'tile length',len(a),'checked',2**n,'joins')
if __name__=='__main__':
    for r,m in [(6,'100010101000101'),(3,'101001010000010001'),(6,'1000000010000010000000100000000001')]:
        check(r,m,*extract(r,m))
