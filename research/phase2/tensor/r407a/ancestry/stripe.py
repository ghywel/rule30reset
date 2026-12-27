# Exact worst loss of the alternating row: k layers above the image (01)^inf, all start states, cells read west
# until every layer is on its alternating track. Reports cells needed for each k (max over start states and phase).
def step(st,w): c,r=st; return (w^(c|r),c)
def need(k,phase):
    # state: tuple of k layers' (c,r); layer i reads layer i-1's cell at the same place
    import itertools
    S=set(itertools.product([(a,b) for a in (0,1) for b in (0,1)],repeat=k)); n=0
    while True:
        # aligned if a single state remains
        if len(S)==1: return n
        w=(phase+n)&1; T=set()
        for s in S:
            inp=w; out=[]
            for c,r in s:
                cell=c; out.append((inp^(c|r),c)); inp=cell
            T.add(tuple(out))
        S=T; n+=1
        if n>60: return None
for k in range(1,8): print(k,[need(k,p) for p in (0,1)])
