import numpy as np, time
t0=time.time()
def step(n,v): full=(1<<n)-1; return ((v>>1)|((v&1)<<(n-1)))^(v|((v<<1)&full)|(v>>(n-1)))
def cyc(f,size):
    s=np.arange(1,size);
    while True:
        p=np.unique(f(s)); p=p[p>0]
        if len(p)==len(s): break
        s=p
    nxt=dict(zip(s.tolist(),f(s).tolist())); seen=set(); out=[]
    for a in s.tolist():
        if a in seen: continue
        c=[];
        while a not in seen: seen.add(a); c.append(a); a=nxt[a]
        out.append(c)
    return out
data=[]
for n in range(3,15):
    for c in cyc(lambda v:step(n,v),1<<n):
        o=((np.array(c)[:,None]>>np.arange(n-1,-1,-1))&1)
        def runs(a):
            p=a.copy(); r=[int(p.sum())]
            for k in range(1,25): p=p*np.roll(a,-k,1); r.append(int(p.sum()))
            return r
        data.append((n,o.size,int(o.sum()),runs(1-o),runs(o)))
print('orbits',len(data))
W=np.array([d[3] for d in data]);R=np.array([d[4] for d in data]);B=np.array([d[2] for d in data]);A=np.array([d[1] for d in data]);w=lambda m:W[:,m-1];r_=lambda m:R[:,m-1]
law={(m,n):((n+1)*(r_(m)+w(m+2*n))-2*w(m)) for m in range(1,9) for n in range(1,9)}
print('law min',min(v.min() for v in law.values())); print('equal with W_m>0',{k:int(((v==0)&(w(k[0])>0)).sum()) for k,v in law.items() if ((v==0)&(w(k[0])>0)).any()})
print('five',(2*B+w(5)-A).min(),'equality',int((2*B+w(5)==A).sum()),'five black',(B-5*r_(5)).min(),'seven',(B-7*r_(7)).min(),'price',min(((r+29)*B+7*r*w(2*r+1)-14*A).min() for r in range(2,12)))
for m in (5,7): k=r_(m)>0; i=np.argmin(np.where(k,B/np.maximum(r_(m),1),1e9)); print('least B/R',m,round(B[i]/r_(m)[i],3),'ring',data[i][0],'orbits with such runs',int(k.sum()))
print('least density without 2r+1 whites on rings 3..14',{2*r+1:round(float((B/A)[w(2*r+1)==0].min()),4) for r in range(2,7)},'floor',{2*r+1:round(14/(r+29),4) for r in range(2,7)})
def west(P):
    m=(1<<P)-1
    def f(s): u=s>>P; v=s&m; return (((u>>1)|((u&1)<<(P-1)))^(u|v))<<P|u
    return f
for P in range(3,10):
    c=cyc(west(P),1<<(2*P)); best=min(np.mean([bin(a>>P).count('1') for a in q])/P for q in c); print('P',P,'least',round(best,4),'14/(P+28)',round(14/(P+28),4),'3/(P+3)',round(3/(P+3),4))
print(round(time.time()-t0,1),'s')
