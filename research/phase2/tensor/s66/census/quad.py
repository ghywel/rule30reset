# Packed groups: J segments of 2^k levels side by side, 39 rows each. Simulates the Lean check and records the units of loss.
import sys,pickle,time
from multiprocessing import Pool
L=open('leaves.txt').read().split(); H=int(L[0]); rows=[int(s[::-1],2) for s in L[1:]]; G=212; Q=192; K1=39; B=G*K1
class Pack:
    def __init__(s,J):
        s.J=J; s.K=K=K1*J; s.P=G*K; s.LOW=LOW=sum(1<<(G*i) for i in range(K))
        s.FULL=LOW*((1<<Q)-1); s.HIGH=LOW*((1<<Q)-2); s.GUARD=LOW<<Q; s.MARK=LOW*((1<<189)-2)
    def rl(s,W): return ((W<<1)&s.HIGH)|((W>>(Q-1))&s.LOW)
    def rr(s,W): return ((W&s.HIGH)>>1)|((W&s.LOW)<<(Q-1))
    def next(s,Y): return s.rl(Y)^(Y|s.rr(Y))
    def runs(s,X,n):
        z=X^(X&s.rl(X))
        for _ in range(n): z=X&s.rl(z)
        return z
    def ends(s,X,k):
        a=X^(X&(s.rl(X)|s.rr(X)))
        z=X^(X&s.rl(X)); n=0
        for q in range(1,k+1):
            while n<3*q: z=X&s.rl(z); n+=1
            a|=z^(z&s.rr(X))
        return a
    def full(s,m): return (((m&s.FULL)+s.FULL)&s.GUARD)==s.GUARD
    def fld(s,W,i): return (W>>(G*i))&((1<<G)-1)
    def covered(s,Y,X):
        a=s.ends(X,11)
        if s.full(a): return 'block'
        sh=[];A,C=X,Y;k=0
        for p in (3,6,12,24,48,96):
            while k<p: A,C=s.rl(A),s.rl(C); k+=1
            sh.append((A,C))
        f=s.fld
        for i in range(s.K):
            if f(a,i): continue
            x,y=f(X,i),f(Y,i); b=K1*(i//K1)
            if not(any(f(A,i)==x and f(C,i)!=y for A,C in sh) or any(f(X,b+j)==x and f(Y,b+j)!=y for j in range(K1))): return None
        return 'pair'
    def top(s,T): return max(s.fld(T,i)>>Q for i in range(s.K))
    def step(s,S,st):
        P=s.P; Y=S&s.FULL; T=S>>P; X=s.next(Y); M=(X^(X&((X<<1)|(X>>1))))&s.MARK
        N=s.FULL^M; Tg=T&s.FULL; R=N+Tg*8; W=R&s.GUARD; Z=N+(W>>Q)
        if Z&s.GUARD:
            c=s.covered(Y,X); assert c and s.full(Tg)
            E=T>>(P+Q); st.append(c); return X+((s.LOW+((E+s.top(T)+4)<<(P+Q)))<<P)
        return X+(((T^Tg)+W+((R|Z)&M))<<P)
def group(a):
    J,k,g,ys=a; p=Pack(J); S=sum(y<<(B*j) for j,y in enumerate(ys[1:]))+(p.LOW<<p.P); st=[]
    for _ in range(1<<k): S=p.step(S,st)
    assert S&p.FULL==sum(y<<(B*j) for j,y in enumerate(ys[:-1])) and p.full(S>>p.P)
    T=S>>p.P; return g,p.top(T)+(T>>(p.P+Q)),len(st),S
def levels(k):
    p=Pack(1); Y=sum(r<<(G*i) for i,r in enumerate(rows)); out=[Y]
    for n in range(1,H):
        Y=p.next(Y)
        if n%(1<<k)==0: out.append(Y)
    return out[::-1]      # out[t] = rows at depth 1+t*2^k
if __name__=='__main__':
    J,k=int(sys.argv[1]),int(sys.argv[2]); t=time.time(); Ys=levels(k); n=len(Ys)-1; print(n,'segments',n//J,'groups, left over',n%J)
    with Pool(9) as pool: r=pool.map(group,[(J,k,g,Ys[J*g:J*g+J+1]) for g in range(n//J)],chunksize=1)
    us=[u for _,u,_,_ in r]; print('units',us,'exceptions',sum(e for _,_,e,_ in r))
    print('total loss',sum(J*192*(u+2) for u in us),'%.1fs'%(time.time()-t))
    pickle.dump((J,k,Ys,us,[S for *_,S in r]),open(f'quad{J}_{k}.pkl','wb'))
