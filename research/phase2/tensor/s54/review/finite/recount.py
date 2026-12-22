# claudeM5 (M325). Independent recount (numpy, own code): P, A, D, the 28-sample language of A, rotation classes, and Lean's rejected list.
import numpy as np, re, sys
N=1<<20; x=np.arange(N,dtype=np.int64)
def block(v):
    for i in range(4): v=((v<<1)|(1 if i else 0))^(v|(v>>1))
    return v
succ=np.stack([block(x|(z<<20))&(N-1) for z in range(16)],1)
def closure(start,forward):
    seen=np.zeros(N,bool); seen[start]=True
    if forward:
        fr=np.array([start])
        while len(fr):
            y=np.unique(succ[fr].ravel()); y=y[~seen[y]]; seen[y]=True; fr=y
    else:
        while True:
            new=seen|seen[succ].any(1)
            if (new==seen).all(): break
            seen=new
    return seen
fw=closure(825650,True); bw=closure(825650,False)
A=fw&bw; P=bw; D=P&~A
np.save('A.npy',np.flatnonzero(A))
print('P',P.sum(),'A',A.sum(),'D',D.sum())
assert (P.sum(),A.sum(),D.sum())==(592631,14179,578452)
# every predecessor of D lies in D (equivalently no edge from A or outside P into D? check: x->y with y in D implies x in D)
src=np.repeat(x,16); dst=succ.ravel(); bad=D[dst]&~D[src]; print('edges into D from outside D:',int(bad.sum()))
# language: words of 28 samples along paths inside A (both endpoints and all vertices in A)
ids=np.flatnonzero(A); E=[np.unique(s[A[s]]) for s in succ[ids]]
idx={v:i for i,v in enumerate(ids)}
nxt=[np.array([idx[int(v)] for v in e]) for e in E]; bit=(ids&1)
lang=set()
def visit(states,word):
    for b in (0,1):
        st=states[bit[states]==b]
        if not len(st): continue
        w=word+str(b)
        if len(w)==28: lang.add(w); continue
        visit(np.unique(np.concatenate([nxt[s] for s in st])),w)
visit(np.arange(len(ids)),'')
print('language',len(lang)); assert len(lang)==3253; open('lang.txt','w').write('\n'.join(sorted(lang)))
rot=lambda w,i:(w+w)[i:i+28]
classes=set()
for w in lang:
    if all(rot(w,i) in lang for i in range(28)):
        classes.add(min(rot(w,i) for i in range(28)))
print('classes with every rotation present:',len(classes),'including white:', '0'*28 in classes)
M='1001001000000000101000000000'
assert min(rot(M,i) for i in range(28)) in classes
reps=[]
for c in classes:
    if c=='0'*28 or c==min(rot(M,i) for i in range(28)): continue
    r=rot(c,c.index('1'))
    if r=='1001001001000000000000000000': r=rot(r,13)
    reps.append(tuple(i for i,ch in enumerate(r) if ch=='1'))
src=open(sys.argv[1]).read(); body=src[src.index('def rejected'):src.index('/-- A sample word')]
lean=[tuple(map(int,re.findall(r'\d+',m))) for m in re.findall(r'\[([\d, ]+)\]',body)]
print('Lean rejected entries',len(lean),'distinct',len(set(lean)))
print('same set as recomputed designated phases:',set(lean)==set(reps))
# each Lean entry is a distinct rotation class and is not M or white
def cls(t): w=''.join('1' if i in t else '0' for i in range(28)); return min(rot(w,i) for i in range(28))
print('classes distinct:',len({cls(t) for t in lean})==20)
open('rejected.txt','w').write('\n'.join(''.join('1' if (i%28) in t else '0' for i in range(101)) for t in lean)+'\n')
