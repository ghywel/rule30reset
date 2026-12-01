# development: in the recurrent part of the alternating two-sided strip, is the west part a function of the east part?
import sys
from math import gcd
sys.setrecursionlimit(10000)
def run(W,A):
    R=1<<W; step=lambda s,zw,ze: (((s<<1)|zw) ^ (s|(s>>1)|(ze<<(W-1)))) & (R-1)
    succ={}
    for s in range(R):
        if s>>A&1 not in (0,1): continue
        out=set()
        for zw in (0,1):
            for ze in (0,1):
                t=step(s,zw,ze)
                if (t>>A&1)!=(s>>A&1): out.add(t)
        succ[s]=out
    # iterate: keep nodes with a predecessor and a successor inside the kept set (bi-infinite paths = recurrent core superset)
    keep=set(succ)
    while True:
        pred={v:0 for v in keep}
        for v in keep:
            for u in succ[v]:
                if u in keep: pred[u]+=1
        new={v for v in keep if pred[v]>0 and any(u in keep for u in succ[v])}
        if new==keep: break
        keep=new
    east={}
    clash=0
    for v in keep:
        e=v>>A; w=v&((1<<A)-1)
        if e in east and east[e]!=w: clash+=1
        east.setdefault(e,w)
    return len(keep),len(east),clash
for W,A in [(9,4),(11,5),(13,6),(14,8),(15,7),(16,10)]:
    print(W,A,"bi-infinite rows %d, distinct east parts %d, east parts with two west parts: %d"%run(W,A))
