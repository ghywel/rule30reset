"""Independent check via vertical histories, Rule 30's truth table and NetworkX.
Every real tail projects to these histories. We never need the converse.
"""
from itertools import product
from collections import deque, defaultdict
from math import gcd
from functools import lru_cache
import networkx as nx
import sys


def nextbit(l,c,r):
    return (30 >> (4*l + 2*c + r)) & 1


def wins(t,b):
    diff=0
    for x in t:
        diff += 1 if x==b else -1
        if diff<=0: return False
    return True


def table(B):
    words=list(product(range(2),repeat=B-1))
    bound=1<<(B-1)
    stop={(b,t,x) for b in (0,1) for t,u in enumerate(words) for x in (0,1)
          if wins(u+(x,),b) or wins(reversed(u+(x,)),b)}
    def successors(ban,h):
        v=[i%2 for i in h]
        x=[0]+v+[0]
        y=[nextbit(*x[i:i+3]) for i in range(len(v))]
        for l,r in product(range(2),repeat=2):
            y[0]=nextbit(l,v[0],v[1] if len(v)>1 else r)
            if len(v)>1: y[-1]=nextbit(v[-2],v[-1],r)
            if any(z in stop for z in zip(ban,h,y)): continue
            yield tuple((2*i+a)%bound for i,a in zip(h,y))
    return bound,successors


def keep(ban,H,successors):
    g=nx.DiGraph()
    for h in H:
        for j in successors(ban,h):
            if j in H: g.add_edge(h,j)
    good=set()
    for c in nx.kosaraju_strongly_connected_components(g):
        # Even at width one, a singleton tail would be constant.
        if len(c)<2: continue
        # Class coordinates from paths going TO a reference node.
        z=next(iter(c))
        d={z:0}
        q=deque([z])
        p=0
        while q:
            h=q.popleft()
            for j in g.pred[h]:
                if j not in c: continue
                if j not in d:
                    d[j]=d[h]+1
                    q.append(j)
                p=gcd(p,d[h]+1-d[j])
        assert p and len(d)==len(c)
        const=set(range(len(ban)))
        reps={}
        for h,m in d.items():
            r=reps.setdefault(m%p,h)
            const={i for i in const if h[i]%2==r[i]%2}
            if len(const)<2: break
        if len(const)<2: good.update(c)
    return good


def search(B,pad,limit):
    n,succ=table(B)
    old={():{()}}
    print('B',B,'extra',pad,flush=True)
    for w in range(1,limit+1):
        new={}
        for left,xs in old.items():
            for b in (0,1):
                ban=left+(b,)
                if w==1:
                    H={(i,) for i in range(n)}
                elif ban[1:] in old:
                    right=defaultdict(list)
                    for y in old[ban[1:]]: right[y[:-1]].append(y[-1])
                    H={x+(i,) for x in xs for i in right[x[1:]]}
                else: continue
                G=keep(ban,H,succ)
                for k in range(pad if w==limit else 0):
                    if not G or len(G)>25000: break
                    # Append any history that supplies the required last-column updates.
                    H={x+(i,) for x in G for i in appendable(B,x[-2:])}
                    G=keep(ban+(None,)*(k+1),H,succ)
                if G: new[ban]={h[:w] for h in G}
        print(w,len(new),sum(map(len,new.values())),*[''.join(map(str,k)) for k in list(new)[:2]],flush=True)
        if not new: return
        old=new


@lru_cache(maxsize=50000)
def appendable(B,pair):
    return tuple(i for i in range(1<<(B-1)) if compatible(B,pair,i))


def compatible(B,west,r):
    if len(west)==1: return True
    l,c=west
    for k in range(1,B-1):
        if nextbit(l>>k&1,c>>k&1,r>>k&1) != (c>>(k-1)&1): return False
        if not any(nextbit(c>>k&1,r>>k&1,x)==(r>>(k-1)&1) for x in (0,1)): return False
    return True


if __name__=='__main__':
    bare=sys.argv[1:]==['--bare']
    for B,w,pad in ((4,10,2),(6,16,8),(8,25,6)):
        if bare:
            search(B,0,17 if B==6 else w)
        else:
            search(B,pad,w)
