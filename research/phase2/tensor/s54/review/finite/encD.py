# claudeM5 (M325). CNF: one eastern row beside 0111 whose 20-cell prefixes lie in a given set at chosen samples, with free samples otherwise.
# usage: encD.py SETNAME NSAMPLES OUT.cnf [step]   SETNAME in {D}
import sys, numpy as np
N=1<<20
def block(v):
    for i in range(4): v=((v<<1)|(1 if i else 0))^(v|(v>>1))
    return v
x=np.arange(N,dtype=np.int64); succ=np.stack([block(x|(z<<20))&(N-1) for z in range(16)],1)
P=np.zeros(N,bool); P[825650]=1
while True:
    q=P|P[succ].any(1)
    if (q==P).all(): break
    P=q
A=np.zeros(N,bool); A[np.load('A.npy')]=1; D=P&~A; assert D.sum()==578452
S=int(sys.argv[2]); out=sys.argv[3]; step=int(sys.argv[4]) if len(sys.argv)>4 else 1
cl=[]; nv=0
def new():
    global nv; nv+=1; return nv
memo={}; nodes=[]
def build(s,d):
    if not len(s): return None
    if d==20: return 'T'
    a=build(s[(s>>d)&1==0],d+1); b=build(s[(s>>d)&1==1],d+1)
    if a is None and b is None: return None
    k=(d,a,b)
    if k not in memo: memo[k]=len(nodes); nodes.append(k)
    return memo[k]
sys.setrecursionlimit(100)
root=build(np.flatnonzero(D),0); print('automaton nodes',len(nodes))
def member(cells):
    v=[new() for _ in nodes]; cl.append((v[root],))
    for i,(d,a,b) in enumerate(nodes):
        c=cells[d]
        for ch,lit in ((a,c),(b,-c)):
            if ch is None: cl.append((-v[i],lit))
            elif ch!='T': cl.append((-v[i],lit,v[ch]))
T=4*(S-1); row=[new() for _ in range(20+T)]
for t in range(T+1):
    if t%4==0 and ((t//4)%step==0 or t//4==S-1): member(row[:20])
    if t==T: break
    nx=[new() for _ in range(len(row)-1)]
    for i,n in enumerate(nx):
        C,R=row[i],row[i+1]
        if i==0:
            if t%4==0: cl+=[(-C,n),(-R,n),(C,R,-n)]
            else: cl+=[(-C,-n),(-R,-n),(C,R,n)]
        else:
            L=row[i-1]; cl+=[(-C,n,L),(-C,-n,-L),(-R,n,L),(-R,-n,-L),(C,R,-n,L),(C,R,n,-L)]
    row=nx
open(out,'w').write(f"p cnf {nv} {len(cl)}\n"+'\n'.join(' '.join(map(str,c))+' 0' for c in cl)+'\n')
print('vars',nv,'clauses',len(cl))
