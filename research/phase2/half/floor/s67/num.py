"""claudeM5 (M381): every S67 inequality on random and structured evolutions, and the patch masks rebuilt from the waves.
usage: python3 -I num.py Rule30BulkDensityPrices.lean"""
import random,re,sys
S=sys.argv[1]  # the new module, Rule30BulkDensityPrices.lean
src=open(S,encoding='utf-8').read(); random.seed(67)
def step(c): n=len(c); return [c[(i-1)%n]^(c[i]|c[(i+1)%n]) for i in range(n)]
def rows(c,T):
    R=[c]
    for _ in range(T): R.append(step(R[-1]))
    return R
bits=lambda v,n:[v>>i&1 for i in range(n)]
W38=bits(0x292608a009,38); W17=bits(0x174d8,17); W5=[1,1,1,0,0]
eth=None
for v in range(1,1<<14):   # the ether: ring 14, density 13/28, no eight whites
    c=bits(v,14); R=rows(c,28)
    if c in R[1:] and sum(map(sum,R[:28]))*28==13*14*28 : eth=c; break
def patches(c,w,T=80):
    P=set(); n=len(c)
    for r,s in zip(*(lambda R:(R[:-1],R[1:]))(rows(c,T))):
        for i in range(n): P.add((tuple(r[(i+k)%n] for k in range(w)),tuple(s[(i+k)%n] for k in range(w))))
    return P
num=lambda t:sum(b<<k for k,b in enumerate(t))
edge=lambda W,r,s:4*r+2*(s>>(W-1))+s%2
B=patches(eth,16)|patches(W38,16); lst=eval(re.search(r'nineBothPatches : List Nat :=\s*(\[.*?\])',src,re.S).group(1))
print('ether',eth and ''.join(map(str,eth)),'both patches',len(B),sorted(edge(16,num(r),num(s)) for r,s in B)==lst)
gm=int(re.search(r'nineGoodRMask : Nat := (0x[0-9a-f]+)',src).group(1),16); print('rows mask',{i for i in range(65536) if gm>>i&1}=={num(r) for r,s in B})
tm=int(re.search(r'tenMask : Nat := (0x[0-9a-f]+)',src).group(1),16); P38=patches(W38,12); print('12-cell mask',{i for i in range(1<<14) if tm>>i&1}=={edge(12,num(r),num(s)) for r,s in P38},len(P38))
P5=patches(W5,5); print('5-cell mask',{i for i in range(128) if 0x20010000040000800000080000000>>i&1}=={edge(5,num(r),num(s)) for r,s in P5},len(P5))
def count(R,p,S0,K,N,w): return sum(all(R[S0+n][(p+i+k)%len(R[0])]==w[k] for k in range(len(w))) for n in range(N) for i in range(K))
def black(R,p,S0,K,N): return sum(R[S0+n][(p+i)%len(R[0])] for n in range(N) for i in range(K))
def out(R,p,S0,K,N,w,P): n0=len(R[0]); return sum((tuple(R[S0+n][(p+i+k)%n0] for k in range(w)),tuple(R[S0+n+1][(p+i+k)%n0] for k in range(w))) not in P for n in range(N) for i in range(K))
seeds=[W38*3,W17*6,W5*20,eth*8,[0]*60+[1]+[0]*60]+[[random.random()<q for _ in range(110)] for q in (.05,.3,.5,.8)]
seeds=[[int(b) for b in c] for c in seeds]; tests=0; tight={}
def chk(name,l,r):
    global tests; tests+=1; assert l<=r,(name,l,r); tight[name]=min(tight.get(name,9e9),r-l)
for c in seeds:
    R=rows(c,70)
    for _ in range(40):
        K,N,S0,p=random.randint(0,60),random.randint(0,30),random.randint(0,35),random.randrange(len(c))
        b=black(R,p,S0,K,N); Z=lambda w:count(R,p,S0,K,N,w)
        z0,z9,z3,zn,z5=Z([0]*4),Z([1,0,0,1]),Z([1]*3),Z([0]*9),Z([1,1,1,0,0])
        chk('imb',abs(2*b+z0-K*N-z9),K+2*N); chk('111',2*b,K*N+z3+2*K+3*N)
        chk('nineprice',780*K*N+out(R,p,S0,K,N,16,B),1680*b+2160*zn+3734*K+4890*N)
        chk('nine',13*K*N,28*b+36*zn+63*K+82*N); chk('11100',17*b,9*K*N+6*z5+11*K+10*N)
        chk('stab',15*b+out(R,p,S0,K,N,5,P5),9*K*N+9*K+11*N)
        run=max((len(m) for r in R[S0:S0+N+1] for m in re.findall('0+',''.join(str(r[(p+i)%len(c)]) for i in range(K+11)))),default=0)
        if run<10: chk('ten',17*K*N,38*b+319*K+341*N); chk('tenstab',459*K*N+3*out(R,p,S0,K,N,12,P38),1026*b+8607*K+9206*N)
        i=p; t=S0; e=lambda t,q:R[t][q%len(c)]
        l=sum(e(t+1,i+j)+e(t,i+j) for j in range(K))+sum(all(e(t,i-1+j+k)==0 for k in range(4)) for j in range(K))+int(e(t,i-1) or (not e(t,i) and not e(t,i+1)))
        r=K+sum([e(t,i-1+j+k) for k in range(4)]==[1,0,0,1] for j in range(K))+int(e(t,i-1+K) or (not e(t,i+K) and not e(t,i+K+1)))
        assert l==r
print('tests',tests,'least margins',tight)
# equality on the waves
for nm,c,T,f in (('w38',W38,2,lambda b,z,A:(28*b+36*z==13*A,b*38==17*A)),('eth',eth,28,lambda b,z,A:(28*b+36*z==13*A,b*28==13*A))):
    R=rows(c,T); print(nm,f(black(R,0,0,len(c),T),count(R,0,0,len(c),T,[0]*9),len(c)*T))
for nm,c,T in (('w17',W17,17),('w5',W5,5)):
    R=rows(c,T); A=len(c)*T; b=black(R,0,0,len(c),T); z=count(R,0,0,len(c),T,[1,1,1,0,0]); print(nm,b/A,z,17*b==9*A+6*z)
R=rows([1,0]*10,4); print('checkerboard',black(R,0,0,20,4)/80,count(R,0,0,20,4,[1,0,0,1]),count(R,0,0,20,4,[1]*3))
