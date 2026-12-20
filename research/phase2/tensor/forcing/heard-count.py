"""Exact mean audible first-split count in audibility.md for A=0,p=1."""
from pathlib import Path
import sys, math

def survey(X,nextbit,output,limit):
    last=2*limit
    d=[0]*last
    active=list(range(last))
    # Append earlier (C,W) pairs from most recent to oldest.
    key=[((X[i]>>1)<<1) | nextbit[i] for i in active]
    depth=0
    while active:
        if depth:
            for v in active:
                key[v] |= X[v-depth] << (2*depth)
        classes=set(key[v] for v in active)
        keep=[]
        for v in active:
            if key[v]^1 in classes:
                d[v]=depth+1
                if v>depth:keep.append(v)
        active=keep;depth+=1
    # Every shorter matched suffix also gives one audible offset.
    cnt=[0]*limit
    for t,n in enumerate(d):
        for s in range(t+1-n,min(t+1,limit)):
            cnt[s]+=1
    if limit<=2048:
        # Compare all pairs, scanning forward.
        raw=[set() for i in range(limit)]
        for s in range(limit):
            for u in range(last):
                if X[s]>>1!=X[u]>>1 or s==u:continue
                for k in range(last-max(s,u)):
                    if nextbit[s+k]!=nextbit[u+k]:
                        raw[s].add(k)
                        break
                    if X[s+k]!=X[u+k]: break
        assert cnt==[len(r) for r in raw]
    print(last,limit,sum(cnt),min(cnt),max(cnt),f'{sum(cnt)/limit:.6f}',f'{sum(cnt)/(limit*math.log2(last)):.6f}',file=output)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    X=bytearray()
    nxt=bytearray()
    for line in Path(sys.argv[1]).read_bytes().splitlines():
        c,w,e=(i-48 for i in line)
        if nxt: assert nxt[-1]==c
        X.append(2*c+w)
        nxt.append(w^(c|e))
    print("2B B sum min max mean mean/log2(2B)")
    for j in range(9,len(X).bit_length()-1):
        survey(X,nxt,sys.stdout,1<<j)
