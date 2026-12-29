"""List elementary two-phase paths with their signed area and first moment.
A meet in the middle on labelled paths. Only matching paths are used.
Bit t of the letter is phase t. A=1, B=2, O=0, X=3.
"""
from itertools import product
from collections import defaultdict


def edges(from_west=True, isolated=True):
    for a,b,c in product(range(4),repeat=3):
        v=[]
        for i in (0,1):
            l,mid,r,y,prev=[(z>>t)&1 for z,t in ((c,i),(b,i),(a,i),(c,1-i),(b,1-i))]
            d=y-((r^(mid|l)) if from_west else (l^(mid|r)))
            if (d and not mid) or (isolated and mid*y*prev*r):
                break
            v.append(d)
        else:
            yield (a,b),(b,c),tuple(v)


def join(n,m,classes,from_west,isolated,wall=False):
    # n equal halves. Closed at the alternating pair A,B.
    f,b=defaultdict(list),defaultdict(list)
    for a,c,d in edges(from_west,isolated):
        f[a].append((c,d))
        b[c].append((a,d))
    def walk(adj,i,path,h,v):
        if i==n:
            if any(v) or '3' in path:
                yield (h,tuple(v)),path
            return
        j = i if adj is f else 2*n-1-i
        for nxt,d in adj[h]:
            if wall and j==0 and nxt[1]!=3:
                continue
            u=v.copy()
            for p in (0,1):
                u[p*m+j%m]+=d[p]
                u[2*m+p*classes+j%classes]+=j*d[p]
            new=path+str(nxt[1]) if adj is f else str(h[1])+path
            yield from walk(adj,i+1,new,nxt,u)
    init=[0]*(2*m+2*classes)
    left=dict(walk(f,0,'',(0,0) if wall else (1,2),init))
    for (h,v),y in walk(b,0,'',(1,2),init):
        k=h,tuple(-z for z in v)
        if k in left:
            return left[k]+y


if __name__=='__main__':
    for m,c in [(1,1),(2,1),(2,2),(6,1),(6,6)]:
        for n in range(4,25):
            p=join(n,m,c,True,True,True)
            if p:
                print('WEST WALL',m,c,len(p),p,flush=True)
                break
        else:
            print('no wall pair in this list',m,c,flush=True)
    for west,isol in [(True,True),(True,False),(False,True)]:
        print('from west',west,'isolated',isol,flush=True)
        for m,c in [(1,1),(2,1),(2,2),(6,1)]:
            for n in range(7,24 if isol else 18):
                p=join(n,m,c,west,isol)
                if p:
                    print(m,c,len(p),p,flush=True)
                    break
            else:
                print('no pair in this list',m,c,flush=True)
