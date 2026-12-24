"""All periodic ancestors of the four-tick seven-site cycle up to a spatial bound."""
from ancestry import canon,cycle,parents
from sys import argv

def trace(L,budget):
    S=cycle(bytes([0,0,0,0,0,0,1]))
    layer=set(S)
    depth=0
    m={}
    while layer:
        nxt=set()
        for x in layer:
            for z in parents(x):
                assert len(z) in [len(x),len(x)*2]
                if len(z)<=L and z not in S:nxt.add(z)
        for z in layer:
            k=len(z)
            v=m.setdefault(k,[0,k,0,0])
            v[0]+=1
            v[1]=min(v[1],sum(z))
            v[2]=depth
            v[3]+=7*sum(z)<=k
        S|=nxt
        depth+=1
        layer=nxt
        if len(S)>budget:
            print('UNKNOWN',depth,len(S))
            break
    for k in sorted(m): print(k,*m[k],flush=True)
    return S
if __name__=='__main__':trace(int(argv[1]),int(argv[2]))
