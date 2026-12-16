"""R218. Quotients of the seven-cell prefix graph respecting one observation."""
from windows import graph,low,even,step,orient
G = graph(7)
cases = dict(white=lambda x:low(x)%2,black=lambda x:max(0,low(x)-1)%2,
             sparse=lambda x:even(x,6),sparseB=lambda x:even(step(x,0),6),
             short=lambda x:int(x%4==2),pair=lambda x:int(x%4==0),
             cut=lambda x:int(orient(x,6)<21))
def shrink(obs):
    vals, f, _ = G
    col = [(x%2,obs(x)) for x in vals]
    def labels(ls):
        keys=list(dict.fromkeys(ls))
        return [keys.index(q) for q in ls]
    a = labels(col)
    while True:
        b = labels([(p,tuple(sorted({a[j] for j in e}))) for p,e in zip(a,f)])
        if b==a:
            break
        a=b
    idx = [a.index(i) for i in range(1+max(a))]
    return dict(zip(vals,a)), [col[i] for i in idx], [sorted({a[j] for j in f[i]}) for i in idx]


def layers(c,f):
    pairs={(i,j) for i,(k,x) in enumerate(c) for j,(l,y) in enumerate(c) if x==y or x is None or y is None}
    def go(edge):
        L=[pairs]
        while True:
            n={(i,j) for i,j in pairs if any((a,b) in L[-1] for a in edge[i] for b in edge[j])}
            if L[-1]==n:return L
            L.append(n)
    return go([[i for i,e in enumerate(f) if j in e] for j in range(len(f))]),go(f)


if __name__=="__main__":
    for name,obs in cases.items():
        m,c,f=shrink(obs)
        L,R=layers(c,f)
        live=L[-1]&R[-1]
        diff={(i,j) for i,j in live if c[i][0]!=c[j][0]}
        seen=set(diff)
        todo=list(seen)
        while todo:
            i,j=todo.pop()
            for a in f[i]:
                for b in f[j]:
                    if (a,b) in live and (a,b) not in seen:
                        seen.add((a,b))
                        todo.append((a,b))
        print(name,len(c),sum(map(len,f)),len(L)-1,len(R)-1,len(diff),len(seen))
        if diff:
            for i,(ki,oi) in enumerate(c):
                print(i,ki,oi,f[i],sorted(j for a,j in seen if i==a))
