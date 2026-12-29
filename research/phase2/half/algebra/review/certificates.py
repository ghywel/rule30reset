"""Exact certificates: P*KN <= Q*B + C*Z(0^(2r+1)) from relations proved in Rule30WhiteRunAlgebra.lean.
Relations per unit area. w_j, a_j: maximal white, black runs of length j. e_j: black runs of length j followed by one white.
Every column (every run length, to infinity) is checked in exact rationals: beyond the last relation the cost is affine in j."""
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
def rels(top):
    # each: (name, kind, rhs, fB, fW, fw(j), fa(j), fe(j), A101, A1001, B1001);  meaning  sum = rhs  or  sum <= rhs
    pos=lambda j,m:max(j-m+1,0); one=lambda c:int(bool(c)); z=lambda j:0
    R=[('area','=',1,1,1,lambda j:j,z,z,0,0,0),
       ('event','=',3,5,3,lambda j:3*pos(j,3)+one(j==1),z,z,0,0,0)]
    for m in range(2,top+1):
        R.append(('pre%d'%m,'=',0,0,0,lambda j,m=m:pos(j,m)-pos(j,m+2),lambda j,m=m:-pos(j,m+1),lambda j,m=m:-one(j>=m),0,0,0))
    R+=[('inh101','<',0,0,0,lambda j:one(j==3)-one(j==1),z,z,1,0,0),('A1','<',0,0,0,lambda j:one(j>=5),z,z,-1,-1,0),
        ('inh1001','<',0,0,0,lambda j:one(j==4)-one(j==2),z,z,0,1,1),('A2','<',0,0,0,lambda j:one(j>=7),z,z,0,-2,0),
        ('I5','<',0,0,0,z,lambda j:pos(j,12),z,0,0,-3),('C1','<',0,0,0,lambda j:one(j>=16)+4*one(j==5)-4*one(j==3),z,z,0,0,0)]
    return R
CASES=((2,24),(3,24),(4,26),(5,33),(6,48),(7,46))
def certify(r,P,Q,C,more=0):
    top=2*r+1+more; R=rels(top); J=max(top,16)+4; n=len(R)
    # dual: y (free for =, >=0 for '<', meaning -y*(sum)>= ...). want  Q*B + C*Z - P = sum_eq y(sum-rhs) - sum_le y*(sum-rhs) + slack(>=0)
    cols=[]
    def add(f,cost): cols.append(([f(x) for x in R],cost))
    add(lambda x:x[3],Q); add(lambda x:x[4],C)
    for j in range(1,J+1):
        add(lambda x:x[5](j),C*max(j-(2*r+1)+1,0)); 
    # a_j with e_j<=a_j: cost(a_j)>=0 and cost(a_j)+cost(e_j)>=0
    for j in range(1,J+1):
        add(lambda x:x[6](j),0); add(lambda x:x[6](j)+x[7](j),0)
    for k in (8,9,10): add(lambda x:x[k],0)
    for f,c in ((5,C),(6,0)): add(lambda x:x[f](J)-x[f](J-1),c)       # slopes: covers every longer run
    sg=np.array([1 if x[1]=='=' else -1 for x in R])
    A=np.array([[a*s for a,s in zip(c,sg)] for c,_ in cols],float); b=np.array([c for _,c in cols],float)
    rhs=np.array([x[2] for x in R],float)
    res=linprog(np.abs(sg)*0-rhs*sg,A_ub=A,b_ub=b,bounds=[(None,None) if x[1]=='=' else (0,None) for x in R],method='highs-ds')
    if res.status or -res.fun<P-1e-9: return None
    rows=[[int(k) for k in a] for a in A]; cost=[c for _,c in cols]
    active=[(rows[k],F(cost[k])) for k in np.argsort(b-A@res.x) if (b-A@res.x)[k]<1e-7]
    active+=[([int(i==k) for i in range(n)],F(0)) for k in range(n) if abs(res.x[k])<1e-9]
    tries=[[F(round(v*d),d) for v in res.x] for d in (1,2,3,4,6,12,120)]+[vertex(active,n)]
    return next((g for g in (check(y,R,rows,cost,sg,J,P) for y in tries if y) if g),False)
def check(y,R,rows,cost,sg,J,P):
    slack=[c-sum(v*a for v,a in zip(y,row) if a) for c,row in zip(cost,rows)]
    if min(slack)<0 or any(v<0 for v,x in zip(y,R) if x[1]=='<') or sum(v*x[2]*int(k) for v,x,k in zip(y,R,sg))<P: return False
    w=slack[2:2+J]; a=slack[2+J:2+3*J:2]; ae=slack[3+J:2+3*J:2]      # past the last threshold the slack is affine in j
    if not all(q[-1]-q[-2]>=0 and q[-1]-q[-2]==q[-2]-q[-3] for q in (w,a,ae)): return False
    return {x[0]:str(v) for x,v in zip(R,y) if v}
def vertex(eqs,n):
    basis={}                                                        # pivot -> reduced row
    for row,c in eqs:
        v=[F(t) for t in row]+[c]
        for p,q in basis.items():
            if v[p]: f=v[p]; v=[s-f*t for s,t in zip(v,q)]
        p=next((k for k in range(n) if v[k]),None)
        if p is None: continue
        f=v[p]; v=[t/f for t in v]
        for k in basis:
            if basis[k][p]: g=basis[k][p]; basis[k]=[s-g*t for s,t in zip(basis[k],v)]
        basis[p]=v
        if len(basis)==n: break
    return [basis[k][n] for k in range(n)] if len(basis)==n else None
if __name__=='__main__':
    for r,C in CASES: print('24KN <= %d B + %d Z(0^%d):'%(3*(r+17),C,2*r+1),certify(r,24,3*(r+17),C))
    print('8/(r+16), least integer C near 12r with a certificate:',
          {r:next((C for C in range(12*r-26,12*r+1) if certify(r,24,3*(r+16),C)),None) for r in range(16,26)})
    print('8/(r+17), least integer C with a certificate (the module has 12r-38). Parent law to length 2r+1, then to 2r+7:')
    for more in (0,6): print('  ',{r:next((C for C in range(24,12*r) if certify(r,24,3*(r+17),C,more)),None) for r in (8,9,10,12,16,20,25)})
