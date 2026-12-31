# Tight edges at the upper bound two. Peel vertices with no incident
# incoming or outgoing edge. Print all surviving prefixes and degrees.
def graph(w):
    n=1<<w
    q=[3]
    edges={}
    seen={3}
    for x in q:
        y=((x*2+1)^(x|(x>>1)))&(n-1)
        j=0 if y%4!=2 else (2 if y%16!=10 else 4)
        stride=n>>(j+(x<n//2))
        targets=list(range((y>>j)%stride,n,stride))
        edges[x]=(j,targets)
        for v in targets:
            if v not in seen:
                q.append(v)
                seen.add(v)
    d={x:0 for x in q}
    while True:
        changed=False
        for x,(a,ys) in edges.items():
            v=max(map(d.get,ys))+a-2
            if v>d[x]:
                d[x]=v
                changed=True
        if not changed:break
    e={(x,y) for x,(a,ys) in edges.items() for y in ys if d[x]==a-2+d[y]}
    while True:
        keep={x for x,y in e}&{y for x,y in e}
        sub={(x,y) for x,y in e if x in keep and y in keep}
        if sub==e:break
        e=sub
    print('width',w,'tight',len(keep),'edges',len(e),'potential',max(d.values()))
    for v in sorted({x&1023 for x in keep}):
        if w<=10:
            print(v,format(v,'010b')[::-1],edges[v][0],d[v],sorted(y for x,y in e if x==v))
    print('first ten bits',sorted({x&1023 for x in keep}))
for w in range(10,17):graph(w)
