"""Tests the statements of one_outlet, cluster_convex and turns_agree_iff on random rows. usage: python3 statements.py  (a few seconds)"""
import random,itertools
random.seed(68)
def rows(x0,T):  # list over [-T-2..W]
    R=[x0]
    for _ in range(T):
        r=R[-1]; n=len(r)
        R.append([ (r[i-1] if i else 0)^((r[i])|(r[i+1] if i+1<n else 0)) for i in range(n)])
    return R
bad=dict(outlet=0,convex=0); tests=0
for trial in range(300):
    W=26;T=16;pad=T+2
    x0=[0]*pad+[random.randint(0,1) for _ in range(W)]+[0]*(T+2)
    R=rows(x0,T);N=len(x0)
    B=[(t,z) for t in range(T+1) for z in range(N) if R[t][z]]
    # components by flood fill within rows<=T
    comp={}
    k=0
    for b in B:
        if b in comp: continue
        st=[b];comp[b]=k
        while st:
            t,z=st.pop()
            for q in((t+1,z),(t-1,z),(t,z+1),(t,z-1)):
                if 0<=q[0]<=T and 0<=q[1]<N and R[q[0]][q[1]] and q not in comp: comp[q]=k;st.append(q)
        k+=1
    runs=[z for z in range(N) if R[T][z] and not(z and R[T][z-1])]
    bad['outlet']+= sorted(comp[(T,z)] for z in runs)!=list(range(k))
    # convex
    by={}
    for b in B: by.setdefault(comp[b],[]).append(b)
    for c,L in by.items():
        for p in L[::3]:
            for q in L[::3]:
                if p[0]<=q[0] and p[1]<=q[1]:
                    for m in B:
                        if p[0]<=m[0]<=q[0] and p[1]<=m[1]<=q[1]:
                            tests+=1; bad['convex']+= comp[m]!=c
print('300 random rows, 16 rows deep: exceptions',bad,'over',tests,'triples')
# turns: exactly one of 2^n left prefixes per word
from collections import Counter
for tr in range(20):
    n=8; right=[1]+[random.randint(0,1) for _ in range(12)]
    C=Counter()
    for w in itertools.product((0,1),repeat=n):
        far=[random.randint(0,1) for _ in range(12)]
        x0=far+list(w)+right; r=rows(x0,n); t,z=0,len(far)+n; out=[]
        for _ in range(n):
            L=r[t][z-1]; out.append(L)
            if L: z-=1
            else: t+=1
        C[tuple(out)]+=1
    assert len(C)==2**n
print('20 random right halves: the 2^8 left words give 2^8 different turn words each time')
