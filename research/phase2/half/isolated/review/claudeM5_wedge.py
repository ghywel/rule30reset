import random
random.seed(11)
def orbit(centre,east,N):
    # columns: build east half by driving, west by inversion; returns dict x-> list over ticks 0..N-1
    n=N+2; row=[centre[0]]+east[:2*N+4]; cols={0:centre[:]}; E=[[] for _ in range(N+1)]
    for t in range(N):
        row[0]=centre[t]
        for x in range(N+1): E[x].append(row[x])
        row=[0]+[row[p-1]^(row[p]|row[p+1]) for p in range(1,len(row)-1)]
    return E
def west(E0,E1,N):
    W=[E0]; a,b=E0,E1  # column x, x+1 ; x-1 at t = new x(t+1) ^ (x(t)|x+1(t)) ; loses one tick per column
    for k in range(1,N):
        c=[a[t+1]^(a[t]|b[t]) for t in range(len(a)-1)]
        W.append(c); a,b=c,a
    return W
bad=0;tests=0;tight=[]
for tr in range(1500):
    N=random.choice((40,90,160)); big=2*N
    kind=tr%5
    if kind==0: p=random.random(); c=[int(random.random()<p) for _ in range(big)]
    elif kind==1:
        c=[];v=random.randrange(2)
        while len(c)<big: c+=[v]*random.randrange(1,60 if v==tr//5%2 else 6); v^=1
    elif kind==2:
        c=[];v=1;j=1
        while len(c)<big: c+=[1]*(3*j)+[0]*(2*j); j+=1
        if tr//5%2: c=[1-x for x in c]
    elif kind==3: c=[1]*big if tr//5%2 else [0]*big; [c.__setitem__(random.randrange(big),c[0]^1) for _ in range(random.randrange(8))]
    else: c=[random.randrange(2) for _ in range(big)]
    c=c[:big]; e=random.choice(([0]*(4*big),[random.randrange(2) for _ in range(4*big)]))
    # evolve to `big` ticks so west columns are known on 0..N-1
    E=orbit(c,e,big); W=west(E[0],E[1],N)
    s=lambda col,x:sum(2*col[t]-1 for t in range(abs(x),N))
    C0=s(E[0],0); M=abs(C0)
    if M==0: continue
    maj=int(C0>0); R=sum(1 for t in range(N) if c[t]==maj and (t==0 or c[t-1]!=maj)); tests+=1
    if 2*R+1>N-M+3: bad+=1
    for k in range(1,N):
        cw=s(W[k],-k)
        if maj and (-1)**k*cw < M-(2*R+1)*k: bad+=1
        if not maj and k%2==0 and -cw < M-2*R-k*(2*R+1): bad+=1
    for m in range(1,N//2):
        ce=s(E[2*m],2*m)
        if maj and ce < M-(18*R-2)*m: bad+=1
        if not maj and -ce < M-(22*R+2)*m: bad+=1
    A={q:sum(abs(s(W[k],-k))**q for k in range(1,N))+M**q+sum(abs(s(E[k],k))**q for k in range(1,N)) for q in (2,4)}
    for q in (2,4):
        lb=M**(q+1)/((q+1)*(2*R+1)) if maj else max(0,M-2*R)**(q+1)/(2*(q+1)*(2*R+1))
        if A[q]<lb-1e-6: bad+=1
print('orbits',tests,'violations',bad)
