#!/usr/bin/env python3
"""Every settled western edge of a row with a leftmost black cell, followed until its period reaches 16.
Two neighbouring settled diagonals fix the next one, except beside a white diagonal, where both start values are tried."""
def follow(limit):
    todo=[((1,),(1,),2,())]; ends={}
    while todo:
        a,b,j,starts=todo.pop()
        while True:
            p=len(a)
            if 1 in b:
                r=b.index(1); x=[0]*p; v=1-a[r]
                for k in range(1,p+1):
                    t=(r+k)%p; x[t]=v; v=a[t]^(b[t]|v)
                a,b,j=b,tuple(x),j+1; continue
            if sum(a)&1:
                a,b=a*2,b*2; p*=2; starts+=((p,j),)
                if p==limit: ends[starts]=ends.get(starts,0)+1; break
            nxt=[]
            for v in (0,1):
                x=[]
                for t in range(p): x.append(v); v^=a[t]
                nxt.append((b,tuple(x),j+1,starts))
            todo.append(nxt[1]); a,b,j,starts=nxt[0]
    return ends
for starts,n in sorted(follow(16).items()):
    print(f"{n} branches:", ", ".join(f"period {p} from diagonal {j}" for p,j in starts))
