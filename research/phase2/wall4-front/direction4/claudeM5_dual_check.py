import itertools
def mk(rule):
    return lambda row: tuple(row[i-1]^rule(row[i],row[i+1]) for i in range(1,len(row)-1))
s30=mk(lambda c,r:c|r); s210=mk(lambda c,r:(1-c)&r)
def twocol(T,step):
    S=set()
    for bits in itertools.product((0,1),repeat=2*T):   # sites -T..T-1 ; index p+T
        row=bits; w=[]
        for t in range(T):  # row covers -T+t..T-1-t, index p+T-t
            w.append((row[T-t-1],row[T-t])); row=step(row)
        S.add(tuple(w))
    return S
def outsum(T,step):
    tot=0
    for xl in itertools.product((0,1),repeat=T):     # sites -T+1..0
        W=set()
        for xr in itertools.product((0,1),repeat=T-1):  # sites 1..T-1
            row=xl+xr; cw=[]
            for t in range(T):   # row covers -T+1+t..T-1-t, index of 0 = T-1-t
                cw.append(row[T-1-t]); row=step(row)
            W.add(tuple(cw))
        tot+=len(W)
    return tot
for T in range(1,8):
    print(T,'r30',len(twocol(T,s30)),2*outsum(T,s30),' r210',len(twocol(T,s210)),2*outsum(T,s210),(T+1)*2**T)
