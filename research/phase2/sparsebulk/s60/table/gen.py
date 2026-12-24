"""Generate the data module Rule30Certificates.GateCover from the output of symbolic.cpp. Usage: python3 gen.py DUMP OUTPUT.lean"""
import sys
import numpy as np
src, out = sys.argv[1:]
P, Q_, parts = 1371, 1250, 11
L=open(src).read().split('\n');w,cnt,Q=map(int,L[0].split())
nodes=[tuple(map(int,x.split())) for x in L[1:cnt-1]];st=[tuple(map(int,x.split())) for x in L[cnt-1:cnt-1+Q]]
assert len(nodes)==cnt-2 and len(st)==Q and st[0][0]==1
for i,(a,b) in enumerate(nodes): assert a<i+2 and b<i+2
A=np.array([[x if x>=0 else Q for x in s[1:]] for s in st])
assert (w, cnt, Q) == (25, 31074, 662)
# Least integer weights at floor lo. Recheck every bound as Python integers.
lo = 100000
x = np.full(Q+1, lo, dtype=np.int64)
x[-1] = 0
i,j = A.T
for k in range(300000):
    y = np.maximum((Q_*(x[i]+x[j])+P-1)//P, lo)
    if np.array_equal(y, x[:-1]):
        break
    if y.max() > 2000000000000000:
        raise OverflowError('weight iteration')
    x[:-1] = y
else:
    raise ValueError('iteration limit reached')
wt = list(map(int, x))
assert wt[0] <= 121000000*lo and min(wt[:Q]) >= lo
for i, (r, a, b) in enumerate(st):
    assert 0 <= r < cnt and -1 <= a < Q and -1 <= b < Q
    assert Q_*(wt[a]+wt[b]) <= P*wt[i]
assert cnt < 2**16 and Q < 4095 and max(wt).bit_length() <= 56
print('width', w, 'states', Q, 'nodes', cnt-2, 'lo', lo, 'root', wt[0])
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

public import Ruliology.CellularAutomata.Rule30GateCover

/-!
Tables for `Rule30GateCover`. State 0 is the set of all right halves. The %d states have sets drawn on
the first %d cells, on one shared decision diagram of %d nodes, and integer weights at rate
`%d/%d`.

The sets come from the driven strip of the first %d cells with free cells beyond it. States were merged
while the growth rate stayed below `%d/%d`. Every set was then enlarged within the limits of its
exits, so that it depends on few cells. The kernel checks only the tables.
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
