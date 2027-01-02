# Independent replay of the transfer theorem in ../rifts/schedules.md: a ring that gains a fixed word at each end (q phases, more than one cell a tick on average at both ends)
# is one ordinary row with two periodic exteriors. Nothing is imported from the programs of that page.
import random, sys
random.seed(556)
def grow(u,P,Q):
    w=P+u+Q; n=len(w); return [w[i-1]^(w[i]|w[(i+1)%n]) for i in range(n)]
def perpre(w,frac):   # least (preperiod, period) of a long one-sided word, seen over its first `frac` cells with at least 3 repeats
    n=len(w)
    for s in range(1,n):
        h=0
        for p in range(1,(n-0)//3+1):
            # smallest h with w[i]=w[i+p] for all i>=h
            k=n-p-1
            while k>=0 and w[k]==w[k+p]: k-=1
            if k+1<=n//3: yield_=(k+1,p); return yield_
        return None
def test(q,Ps,Qs,seed,T):
    L=sum(map(len,Ps)); R=sum(map(len,Qs))
    # edge words: run two very different starts until their ends agree far enough
    need=700; a=[0]; b=[random.getrandbits(1) for _ in range(9)]; cyc=need//min(L-q,R-q)+2
    if cyc*q*(L+R)>60000: return None
    for t in range(cyc*q): a=grow(a,Ps[t%q],Qs[t%q]); b=grow(b,Ps[t%q],Qs[t%q])
    west=[];east=[]
    for j in range(q):
        assert a[:need]==b[:need] and a[-need:]==b[-need:]
        west.append(a[:need]); east.append(a[-need:][::-1]); a=grow(a,Ps[j],Qs[j]); b=grow(b,Ps[j],Qs[j])
    wp=[perpre(z,1) for z in west]; ep=[perpre(z,1) for z in east]
    if None in wp or None in ep: return None
    assert all(h==0 for h,p in wp),"the western word has a transient"
    h=[x[0] for x in ep]; l=[len(x) for x in Ps]; r=[len(x) for x in Qs]
    m=max(-(-max(x+1 for x in l)//(L-q)),-(-max(h[j]+r[j]+1 for j in range(q))//(R-q)))
    u=list(seed)
    for t in range(m*q): u=grow(u,Ps[t%q],Qs[t%q])
    # one ordinary row from now on
    M=2*T+5; z,pz=west[0],wp[0][1]; y,(h0,py)=east[0],ep[0]; n=len(u); keep=n-h0
    line=[z[(-i)%pz] for i in range(M,0,-1)]+u[:keep]
    def ey(off): return y[h0+((off-h0)%py)]
    line+=[ey(n-1-(keep+k)) for k in range(M)]
    A=M                                                   # index of the ring's first cell on the line
    for t in range(T):
        j=t%q; u=grow(u,Ps[j],Qs[j]); line=[line[i-1]^(line[i]|line[i+1]) if 0<i<len(line)-1 else 0 for i in range(len(line))]; A-=l[j]; jj=(j+1)%q
        k=len(u)-h[jj]
        # cells still right on the finite line: index >= t+1 and < len-(t+1)
        lo=max(0,t+1-A); hi=min(k,len(line)-(t+1)-A)
        if line[A+lo:A+hi]!=u[lo:hi]: return ("MISMATCH",t,q,Ps,Qs)
    return (pz,py,max(h))
ok=0;skip=0;kinds={}
while ok<int(sys.argv[1]):
    q=random.choice([1,1,2,2,3,4]); Ps=[[random.getrandbits(1) for _ in range(random.randint(1,4))] for _ in range(q)]; Qs=[[random.getrandbits(1) for _ in range(random.randint(1,4))] for _ in range(q)]
    if sum(map(len,Ps))<=q or sum(map(len,Qs))<=q: continue
    seed=[random.getrandbits(1) for _ in range(random.randint(1,12))]
    try: res=test(q,Ps,Qs,seed,30)
    except RecursionError: res=None
    if res is None: skip+=1; continue
    assert res[0]!="MISMATCH",res
    ok+=1; kinds[res[:2]]=kinds.get(res[:2],0)+1
print("schedules that agree with one ordinary row for 30 ticks:",ok,"| periods too long for the 700 cells looked at:",skip)
print("commonest (west, east) periods:",sorted(kinds.items(),key=lambda x:-x[1])[:12])
