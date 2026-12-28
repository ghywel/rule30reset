"""Can a discrepancy prefix 1^r 0 ... force a reset? Read time left to right."""
from pulses import dry,show

def tail(w,c,k):
    """Undo one right-moving step, padding with c on the left."""
    out=0
    a=b=c
    for j in range(k):
        a,b=b,((w>>j)&1)^(a|b)
        out|=b<<j
    return out

def back(x,k):
    a,b=0,x
    out=0
    for j in range(k):
        out|=(b&1)<<j
        a,b=b,(a>>1)^(a|b)
    return out

def test(h):
    k=2*h
    states={(c,x):tail(back(x,k),c,k) for c in (0,1) for x in range(1<<h)}
    start=states.copy()
    results=[]
    while True:
        r=len(results)+1
        live=[[],[]]
        for (c,x),w in states.items():
            q=(x<<r)+c*((1<<r)-1)
            assert back(q,2*r+k)>>(2*r)==w
            if r>=2:
                ok=all(len(u)%3!=1 for u in show(w,k).split('0')[:-1])
                assert dry(q,r+h)==ok
                if ok:live[c].append(x)
        miss={(x^y) for x in live[0] for y in live[1]}
        results.append(set(range(0,1<<h,2))-miss)
        states={t:tail(w,0,k) for t,w in states.items()}
        if start==states:break
    results[0]={z for z in range(0,1<<h,2) if not any(dry((x<<1),1+h) and dry(((x^z)<<1)|1,1+h) for x in range(1<<h))}
    # After one full return, r=1 needs a separate check (the starting 11 touches the tail).
    r=1+len(results)
    new={z for z in range(0,1<<h,2) if not any(dry((x<<r),r+h) and dry(((x^z)<<r)|((1<<r)-1),r+h) for x in range(1<<h))}
    print('h',h,'tail period',len(results),'r=1',len(results[0]),'return',len(new))
    results[0]=new
    f={show(z,h):sorted((i+1)%len(results) for i,bad in enumerate(results) if z in bad) for z in range(0,1<<h,2)}
    print('runs by ending',[(z,a)for z,a in sorted(f.items()) if a][:12])
    print('all r with some exclusion',sorted(set().union(*map(set,f.values()))))
if __name__=='__main__':
    for h in range(1,9):test(h)
