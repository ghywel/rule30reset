# claudeM5 (M325). Words readable along paths inside A (free 4-bit extensions each block). For each departure word find its shortest
# unreadable factor, then the minimal forbidden factors used, and the largest vertex set the subset test must carry.
import numpy as np
N=1<<20
def block(v):
    for i in range(4): v=((v<<1)|(1 if i else 0))^(v|(v>>1))
    return v
A=np.load('A.npy'); inA=np.zeros(N,bool); inA[A]=True
x=A.astype(np.int64); succ=np.stack([block(x|(z<<20))&(N-1) for z in range(16)],1)
pos=np.full(N,-1); pos[A]=np.arange(len(A)); S=[np.unique(pos[s[inA[s]]]) for s in succ]; bit=A&1
from functools import lru_cache
def run(word):
    """sizes of the vertex sets along word; returns (readable, max size)"""
    cur=np.arange(len(A)); mx=0
    for k,c in enumerate(word):
        cur=cur[bit[cur]==int(c)]; mx=max(mx,len(cur))
        if not len(cur): return False,mx,k
        if k+1<len(word): cur=np.unique(np.concatenate([S[i] for i in cur]))
    return True,mx,len(word)
L=set(open('lang.txt').read().split()); M='1001001000000000101000000000'; rot=lambda w,i:(w+w)[i:i+28]
deps=[]
for i in range(-1,28):
    p='0'*28 if i<0 else rot(M,i)
    for h in range(28):
        if i<0 and h in (2,3): continue
        q=list(p); q[0]='10'[int(q[0])]
        if h: q[h]='10'[int(q[h])]
        deps.append(p*3+''.join(q))
memo={}
def readable(w):
    if w not in memo: memo[w]=run(w)
    return memo[w]
mins=set(); lens=[]; biggest=0
for w in deps:
    best=None
    for n in range(1,29):
        for s in range(len(w)-n+1):
            f=w[s:s+n]; ok,mx,_=readable(f)
            if not ok: best=f; break
        if best: break
    if best is None: continue
    # shrink to a minimal forbidden word
    while True:
        if not readable(best[1:])[0]: best=best[1:]
        elif not readable(best[:-1])[0]: best=best[:-1]
        else: break
    mins.add(best); lens.append(len(best)); biggest=max(biggest,readable(best)[1])
from collections import Counter
print('departures with an unreadable factor:',len(lens),'shortest-factor lengths',sorted(Counter(lens).items()))
print('distinct minimal forbidden words used:',len(mins),' largest vertex set carried:',biggest)
# greedy cover
cover=[]; left=[w for w in deps if any(m in w for m in mins)]
while left:
    m=max(sorted(mins,key=lambda m:(len(m),m)),key=lambda m:sum(m in w for w in left)); cover.append(m); left=[w for w in left if m not in w]
print('greedy cover size',len(cover),'lengths',sorted(len(m) for m in cover))
for m in sorted(cover,key=len)[:12]: print('  ',m)
