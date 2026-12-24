"""claudeM5 (S59 assembly): test doubling_total, doubling_early and the ray identity by direct simulation.
Rows are integers; wheels are counted from the leftmost black cell. The charge is summed along rays, not from the identity."""
import random
T=1500
def run(cells,T):              # cells: list of 0/1, site 0 first, cells[0]=1; returns black(t,p)
    n=len(cells); off=T+4; w=n+2*T+8; x=sum(b<<(off+i) for i,b in enumerate(cells)); R=[x]
    m=(1<<w)-1
    for _ in range(T): x=((x<<1)^(x|(x>>1)))&m; R.append(x)   # bit i = site i-off; left neighbour is bit i-1
    return lambda t,p:(R[t]>>(off+p))&1
def check(cells,cols,label):
    b=run(cells,T); wheel=lambda j,t:b(t,j-t)
    d=lambda t,p:(b(t,p-1)-(1-b(t,p-1)))*(1 if not b(t,p) and not b(t,p+1) else 0)
    found=[]
    for J in range(1,31):      # doublings by simulation: white for t in [600,1100], next wheel antiperiodic at 2^(r+1)<=2^J
        if any(wheel(J,t) for t in range(600,1101)): continue
        for r in range(0,6):
            p=2**(r+1)
            if all(wheel(J+1,t+p)!=wheel(J+1,t) for t in range(600,1000)): found.append((J,r)); break
    worst=0; bad=0; out=[]
    for J,r in found:
        p=2**(r+1); assert r<J
        S=next(s for s in range(0,700) if not any(wheel(J,t) for t in range(s,1100)) and all(wheel(J+1,t+p)!=wheel(J+1,t) for t in range(s,1000)))
        assert S<=2**(J+1)
        for i in (0,1,2):
            for c in cols:
                D=abs(c); lim=2*S+3*p+J+7+D+2*D*D; tot=ch=mx=0
                for t in range(700):
                    m=max(0,(t+c-J-i)//2); ch+=sum((-1)**k*d(t-1-k,c-k) for k in range(min(m,t))) if m<=t else 0
                    if m>t: ch=None; break        # ray leaves the past: only for c > J, skipped here
                    tot+=2*b(t,c)-1; mx=max(mx,abs(tot-2*ch))
                if ch is None: continue
                bad+=mx>lim; worst=max(worst,mx/lim)
        out.append((J,p,S))
    print(label,'doublings (J,p,S):',out,'violations',bad,'largest ratio to the bound %.2f'%worst)
check([1],[-6,0,5],'seed')
random.seed(30)
for k in range(6): check([1]+[random.getrandbits(1) for _ in range(random.randint(3,40))],[-3,0,4],'row %d'%k)
