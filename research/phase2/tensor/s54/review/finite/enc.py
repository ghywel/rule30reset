# claudeM5 (M325). CNF for one eastern row beside the wall 0111 with prescribed samples; first and last 20-cell prefixes in A.
# usage: enc.py WORD OUT.cnf [every]   ('?' = free sample; every=n also states A membership at every n-th sample)
import sys, numpy as np, os
from pathlib import Path
word=sys.argv[1]; out=sys.argv[2]; every=int(sys.argv[3]) if len(sys.argv)>3 else 0
N=1<<20
def block(x):
    for i in range(4): x=((x<<1)|(1 if i else 0))^(x|(x>>1))
    return x
if not os.path.exists('A.npy'):
    x=np.arange(N,dtype=np.int64); g=np.stack([block(x|(z<<20))&(N-1) for z in range(16)],1)
    f=np.zeros(N,bool); f[825650]=1
    fr=np.array([825650])
    while len(fr):
        y=np.unique(g[fr]); y=y[~f[y]]; f[y]=1; fr=y
    p=np.zeros(N,bool); p[825650]=1
    while True:
        q=p|p[g].any(1)
        if (q==p).all(): break
        p=q
    np.save('A.npy',np.flatnonzero(p&f))
A=np.load('A.npy'); assert len(A)==14179
S=len(word); T=4*(S-1); W=20+T
cl=[]; nv=0
def new():
    global nv; nv+=1; return nv
# automaton of A, cells read from site 1
memo={}; nodes=[]
def build(s,d):
    if not len(s): return None
    if d==20: return 'T'
    a=build(s[(s>>d)&1==0],d+1); b=build(s[(s>>d)&1==1],d+1)
    if a is None and b is None: return None
    k=(d,a,b)
    if k not in memo: memo[k]=len(nodes); nodes.append(k)
    return memo[k]
root=build(A,0)
def accepts(x):
    k=root
    for d in range(20):
        k=nodes[k][1+((x>>d)&1)]
        if k is None: return False
    return k=='T'
import random
As=set(A.tolist()); assert all(accepts(x) for x in As)
assert not any(accepts(x^(1<<j)) for x in As for j in range(20) if x^(1<<j) not in As)
assert not any(accepts(x) for x in random.sample(range(N),20000) if x not in As)
def member(cells):
    v=[new() for _ in nodes]; cl.append((v[root],))
    par={}
    for i,(d,a,b) in enumerate(nodes):
        c=cells[d]
        for ch,lit in ((a,c),(b,-c)):
            if ch is None: cl.append((-v[i],lit))
            elif ch!='T': cl.append((-v[i],lit,v[ch])); par.setdefault(ch,[]).append(v[i])
    for ch,ps in par.items(): cl.append(tuple([-v[ch]]+ps))
row=[new() for _ in range(W)]
for t in range(T+1):
    if t%4==0:
        k=t//4
        if word[k]!='?': cl.append(((row[0] if word[k]=='1' else -row[0]),))
        if k in (0,S-1) or (every and k%every==0): member(row[:20])
    if t==T: break
    nx=[new() for _ in range(len(row)-1)]
    for i,n in enumerate(nx):
        C,R=row[i],row[i+1]
        if i==0:
            if t%4==0: cl+= [(-C,n),(-R,n),(C,R,-n)]
            else: cl+= [(-C,-n),(-R,-n),(C,R,n)]
        else:
            L=row[i-1]
            cl+= [(-C,n,L),(-C,-n,-L),(-R,n,L),(-R,-n,-L),(C,R,-n,L),(C,R,n,-L)]
    row=nx
with open(out,'w') as f:
    f.write(f"p cnf {nv} {len(cl)}\n"); f.write('\n'.join(' '.join(map(str,c))+' 0' for c in cl)+'\n')
print('nodes',len(nodes),'vars',nv,'clauses',len(cl),'width',W)
