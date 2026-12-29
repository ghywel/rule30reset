# The 17 statements of S71 and the review's two, replayed from the Lean statements only. Rows shrink by a cell each side: no wrap.
import numpy as np, sys
rng=np.random.default_rng(71)
def hist(row,T):          # rows shrink by one each side: exact, no boundary assumption
    H=[row.astype(bool)]
    for _ in range(T):
        r=H[-1]; H.append(r[:-2]^(r[1:-1]|r[2:]))
    return H              # H[t][k] is column k-off+t
def win(r,w,pat):         # pat string, windows starting at each index
    ok=np.ones(len(r)-w+1,bool)
    for j,c in enumerate(pat): ok&=(r[j:len(r)-w+1+j]==(c=='1'))
    return ok
def test(row,S,K,N,rs):
    T=S+N; H=hist(row,T); off=0
    # choose p so that windows up to W fit at every tick
    W=2*max(rs)+6; L=len(row); p=T+3
    assert p+K+W+2<L-T
    def cnt(pat):
        w=len(pat); s=0
        for n in range(N):
            t=S+n; r=H[t]; a=p-t   # column c is index c-t
            s+=int(win(r[a:a+K+w-1],w,pat).sum()) if K>0 else 0
        return s
    B=cnt('1'); KN=K*N; out=[]
    z={}
    def Z(m,suf=''):
        if (m,suf) not in z: z[m,suf]=cnt('0'*m+suf)
        return z[m,suf]
    c=lambda s:z.setdefault(s,cnt(s))
    def chk(name,lhs,rhs): out.append((rhs-lhs,name)); assert lhs<=rhs,(name,lhs,rhs,K,N)
    d=2*B+Z(3)-KN-c('100'); chk('imb+',d,K+N); chk('imb-',-d,K+N)
    d=5*B+3*Z(3)+c('101')-3*KN; chk('ev+',d,2*K+5*N); chk('ev-',-d,2*K+5*N)
    chk('35',5*B,3*KN+2*K+2*N)
    d=c('1100')-c('1001'); chk('w4+',d,K+N); chk('w4-',-d,K+N)
    d=Z(4)+6*c('1000')+2*c('101')+5*c('1001')-KN; chk('two+',d,9*K+16*N); chk('two-',-d,9*K+16*N)
    chk('1111',c('1111'),3*c('1001')+K+2*N)
    for m in range(2,12):
        d=Z(m)-Z(m+2)-c('1'*(m+1))-c('1'*m+'01'); chk('pre+',d,K+N); chk('pre-',-d,K+N)
    main=[]
    chk('five',KN,2*B+Z(5)+K+3*N)
    for r in rs:
        if r>=1: chk('eo%d'%r, r*(Z(3)-Z(2*r+1)), (r-1)*(Z(2)-Z(2*r+2))+2*r*r*K+(12*r**3+12*r*r)*N)
        if r>=2:
            l,h=3*KN+(r-2)*c('101'),(r+4)*B+3*Z(2*r+1)+3*(r-1)*Z(2*r+1,'1'); chk('A',l,h+(6*r*r+9*r)*K+(36*r**3+36*r*r+21*r)*N); main.append(('A',r,(h-l)/KN if KN else 0))
        if r>=2: chk('uniform',8*KN,(r+17)*B+4*r*Z(2*r+1)+(83*r+120)*K+(48*r**3+156*r*r+280*r+213)*N)
        if r>=3:
            l=30*KN+6*(r-1)*c('101')+(9*r+6)*c('10001')+(15*r-40)*Z(2*r+3); h=6*(r+9)*B+(15*r-10)*Z(2*r+1); chk('B',l,h+66*r*K+(300*r**3+700*r*r)*N); main.append(('B',r,(h-l)/KN if KN else 0))
        if r>=8:
            l=24*KN;h=3*(r+17)*B+(12*r-38)*Z(2*r+1); chk('C17',l,h+(249*r+285)*K+(144*r**3+468*r*r+840*r+638)*N); main.append(('C17',r,(h-l)/KN if KN else 0))
        if r>=25:
            l=24*KN;h=3*(r+16)*B+(12*r-26)*Z(2*r+1); chk('C16',l,h+(249*r+84)*K+(144*r**3+324*r*r+516*r+170)*N); main.append(('C16',r,(h-l)/KN if KN else 0))
    return main
worst={}
rs=[1,2,3,4,5,8,10,25,30]
def starts():
    L=6000
    for q in (.5,.1,.02,.005,.9): yield 'rand%.3f'%q, rng.random(L)<q
    yield 'zero',np.zeros(L,bool)
    yield 'one',np.ones(L,bool)
    yield 'alt',np.arange(L)%2==1
    s=np.zeros(L,bool); s[L//2]=True; yield 'seed',s
    for n in (7,14,25,30,38,52,62): 
        w=rng.random(n)<.5; yield 'per%d'%n, np.resize(w,L)
    # rows whose late history has large white triangles: white runs of length 2r between single blacks / 11 blocks
    for g in (6,10,16,20,50,60):
        for b in ('1','11','111','1011'):
            u=np.array([c=='1' for c in b+'0'*g]); yield 'gap%d_%s'%(g,b), np.resize(u,L)
for name,row in starts():
    for S,K,N in ((0,4000,60),(300,3500,300),(0,3,200),(5,1,1),(0,0,4),(0,7,0)):
        for f,r,v in test(row,S,K,N,rs):
            if K>=3500: worst[f,r]=min(worst.get((f,r),(9e9,)),(v,name,S,K,N))
print('no violation'); 
for k in sorted(worst): print(k,worst[k])
