"""White on the right. Enumerate every source record whose reconstructed band is dry.
Time and distance increase from the low bit. Output strings read earliest first."""
def dry(q,n):
    a,b=0,q
    run=0
    for i in range(2*n):
        if b&1:run=(run+1)%3
        elif run==1:return False
        else:run=0
        a,b=b,(a>>1)^(a|b)
    return True

def show(q,n):
    return format(q,'0%db'%n)[::-1]

def census(n):
    S=[0]
    old=set()
    for i in range(n):
        m=1<<i
        S=[w for z in S for w in (z,z+m) if dry(w,i+1)]
        masks={a^b for a in S for b in S}
        missing=set(range(2*m))-masks
        fresh=sorted(show(w,i+1) for w in missing if w%m not in old)
        print('bits',i+1,'single',len(S),'masks',len(masks),'missing',len(missing),'new',len(fresh),fresh[:12],flush=True)
        if i<=6: print('dry',sorted(show(w,i+1) for w in S))
        old=missing
    for k in range(1,min(n,11)+1):
        h=1<<k
        p={w%h for w in S}
        u=sorted(show(w,k) for w in set(range(h))-{a^b for a in p for b in p})
        print('prefix',k,len(p),len(u),u[:10])

if __name__=='__main__':census(18)
