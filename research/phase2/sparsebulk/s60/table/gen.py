# gen5.py DUMP OUT.lean P Q PARTS : kernel tables and checks for Rule30GateCover
import sys
from fractions import Fraction
import numpy as np
src,out,P,Q_,parts=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
L=open(src).read().split('\n');w,cnt,Q=map(int,L[0].split())
nodes=[tuple(map(int,x.split())) for x in L[1:cnt-1]];st=[tuple(map(int,x.split())) for x in L[cnt-1:cnt-1+Q]]
assert len(nodes)==cnt-2 and len(st)==Q and st[0][0]==1
for i,(a,b) in enumerate(nodes): assert a<i+2 and b<i+2
A=np.array([[x if x>=0 else Q for x in s[1:]] for s in st])
M=np.zeros((Q,Q))
for i,(a,b) in enumerate(A):
    for z in (a,b):
        if z<Q: M[i,z]+=1
def least(lam):
    act=np.zeros(Q,bool) # rows where v = Mv/lam
    for k in range(200):
        B=np.eye(Q);rhs=np.ones(Q);B[act]-=M[act]/lam;rhs[act]=0
        v=np.linalg.solve(B,rhs)
        new=act|((M@v)/lam>1+1e-12)
        if (new==act).all(): break
        act=new
    if v.min()<1-1e-6: return None
    return np.append(np.maximum(v,1),0)
lam=P/Q_
# spectral bound
x=np.ones(Q+1);x[Q]=0
for k in range(6000):
    y=x[A[:,0]]+x[A[:,1]];r=(y/np.maximum(x[:Q],1e-300)).max();x[:Q]=np.maximum((y+.6*x[:Q])/(y+.6*x[:Q]).max(),1e-250)
best=None
for th in (.9,.97,.99,.995,.998,.999):
    l2=r+(lam-r)*th;v=least(l2)
    if v is None: continue
    S=1
    while True:
        wt=[int(np.ceil(S*z)) for z in v[:Q]]+[0]
        if all(Q_*(wt[a]+wt[b])<=P*wt[i] for i,(a,b) in enumerate(A)): break
        S=S*2 if S>=1 else 1
    lo=min(wt[:Q]);c=wt[0]/lo
    if best is None or c<best[0]: best=(c,wt,lo,l2)
c,wt,lo,l2=best
open(out+'.nums','w').write(f'{wt[0]} {lo}')
print(f'width {w} nodes {cnt-2} states {Q} rate bound {r:.6f} constant {wt[0]}/{lo} = {c:.1f} weight bits {max(wt).bit_length()}')
NB=36;assert cnt<2**16 and Q<4095 and max(wt).bit_length()<=56
def blocks(vals,bits): 
    B=[]
    for i in range(0,len(vals),256): B.append(sum(v<<(bits*k) for k,v in enumerate(vals[i:i+256])))
    return B
def tree(B,lo,hi):
    if hi-lo==1: return f'.leaf {hex(B[lo])}'
    m=(lo+hi)//2
    return f'.fork {m-1} ({tree(B,lo,m)}) ({tree(B,m,hi)})'
nv=[a|b<<16 for a,b in nodes];sv=[r_|(d0+1)<<16|(d1+1)<<28|wt[i]<<40 for i,(r_,d0,d1) in enumerate(st)]
nb,sb=blocks(nv,32),blocks(sv,96)
import math
kk=max(0,math.ceil(math.log2(Q/parts)));step=2**kk;np_=math.ceil(Q/step)
o=[]
o.append("""module

public import S60GateCover

/-!
Tables for `Rule30GateCover`. State 0 is the set of all right halves. The %d states have sets drawn on
the first %d cells, on one shared decision diagram of %d nodes, and integer weights at rate `%d/%d`.

The sets come from the driven strip of the first %d cells with free cells beyond it. States were merged
while the growth rate stayed below `%d/%d`, and every set was then enlarged, where the exits allow it,
until it depends on few cells. The kernel checks only the tables.
-/

public section

namespace Ruliology.CellularAutomata.Rule30Certificates.GateCover

open Ruliology.CellularAutomata.Rule30GateCover
""" % (Q,w,cnt-2,P,Q_,w,P,Q_))
o.append('/-- The sets of rows. -/\ndef nodes : Table :=\n  '+tree(nb,0,len(nb))+'\n')
o.append('/-- The states: their sets, exits and weights. -/\ndef states : Table :=\n  '+tree(sb,0,len(sb))+'\n')
for j in range(np_): o.append(f'theorem part{j} : block nodes states {w} {Q} {P} {Q_} {lo} {kk} {j*step} = true := by decide +kernel')
o.append(f'''
/-- Every state is right. -/
theorem sound : ∀ j < {Q}, good nodes states {w} {Q} {P} {Q_} {lo} j = true := by
  intro j hj''')
for j in range(np_-1): o.append(f'  by_cases h{j} : j < {(j+1)*step}\n  · exact block_sound part{j} j (by omega) (by omega) hj')
o.append(f'  exact block_sound part{np_-1} j (by omega) (by omega) hj')
o.append(f'\ntheorem start : root states 0 = 1 := by decide +kernel\ntheorem start_weight : weight states 0 = {wt[0]} := by decide +kernel\n')
o.append('end Ruliology.CellularAutomata.Rule30Certificates.GateCover\n')
open(out,'w').write('\n'.join(o))
