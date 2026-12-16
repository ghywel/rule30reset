"""Bit-sliced check of gptM5's width-15 backward decoder (K146), the Python twin of DecoderCert.lean.
Bit r of every integer below belongs to final row r (r < 2^15). dead(5, ...) checks six masks and
passes; dead(4, ...) (five masks) fails, as the exhaustive count of K144 predicts. About 1 s."""
import sys, time
MASKS=int(sys.argv[1]) if len(sys.argv)>1 else 6
W=1<<15; ALL=(1<<W)-1
def col(k):
    v=0
    for r in range(W):
        if r>>k&1: v|=1<<r
    return v
N=[col(k) for k in range(15)]
X=lambda a,b:a^b; O=lambda a,b:a|b; A=lambda a,b:a&b; NOT=lambda a:a^ALL
def pred(n,c,e):
    acc=[c]; p1,p2=c,e
    for b in reversed(n[1:]):
        p=X(b,O(p1,p2)); acc.insert(0,p); p2=p1; p1=p
    return acc
def ind(r): return [A(r[k],A(NOT(r[k+1]),r[k+2])) for k in range(len(r)-2)]
def alleq(xs,ys):
    v=ALL
    for a,b in zip(xs,ys): v=A(v,NOT(X(a,b)))
    return v
def normdiff(x,y):
    v=0
    for k in range(14): v=O(v,X(x[k],y[k]))
    return O(v,X(O(x[13],x[14]),O(y[13],y[14])))
nodes=0
def dead(n,L,x,y):
    global nodes; nodes+=1
    L2=A(L,alleq(ind(x),ind(y)))
    if L2==0: return ALL
    if n==0: return NOT(L2)
    acc=ALL
    for c in (0,ALL):
      for e in (0,ALL):
        px=pred(x,c,e)
        for c2 in (0,ALL):
          for e2 in (0,ALL):
            acc=A(acc,dead(n-1,L2,px,pred(y,c2,e2)))
    return O(NOT(L2),acc)
t0=time.time(); ok=True
for a in (0,ALL):
  s=N[:14]+[X(N[14],a)]
  valid = ALL if a==0 else N[13]
  for c in (0,ALL):
   for e in (0,ALL):
    x=pred(N,c,e)
    for c2 in (0,ALL):
     for e2 in (0,ALL):
      y=pred(s,c2,e2)
      L=A(valid,normdiff(x,y))
      d=dead(MASKS-1,L,x,y)
      if O(NOT(L),d)!=ALL: ok=False; print("FAIL",a!=0,c!=0,e!=0,c2!=0,e2!=0)
print("ok" if ok else "fail", "nodes",nodes, "%.1fs"%(time.time()-t0))
