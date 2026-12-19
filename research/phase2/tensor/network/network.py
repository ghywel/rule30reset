"""Check the physical edits, compute shortest contradictions and test against the literal graph."""
from pathlib import Path
from collections import deque
from itertools import product
def tick(x):
    return (x<<2) ^ ((x<<1)|x)
def all_rows(n):
    seed=[1]
    for t in range(n):
        seed.append(tick(seed[-1]))
    return seed
def check(seed):
    hits={}; base=set()
    for line in Path('edits.txt').read_text().splitlines():
        v,s,j=line.split()
        v,j=int(v),int(j)
        assert 0<=v<len(seed)-1 and 0<j<=v+1 and v not in hits
        assert set(s)<={'0','1'}
        east=(s*((v+1)//len(s)+1))[:v+1]
        alt=(1|int(east[::-1],2)<<1)^(1<<j)
        for i in range(v+1):
            assert not (alt^seed[i])>>i&1
            alt=tick(alt)
        assert (alt^seed[v+1])>>(v+1)&1 and not seed[v]>>v&1
        hits[v]=(s,j)
        if s=='0': base.add(v)
    return hits,base

def bits(seed,t,d):
    return ((seed[t]>>(t+1)&1)<<d) | sum(((seed[t+1-i] >> (t+1-2*i))&1) << (d-i)
        for i in range(1,d+1) if t+1>=2*i)
def data(seed,H,d,a=0,b=8191):
    return [(t,bits(seed,t,d)) for t in sorted(H) if max(d-1,a)<=t<=b]

def arcs(records,d,p):
    phases={}; g={}
    mask=(1<<(d+1))-1
    for t,r in records:
        others=phases.setdefault(t%p,{})
        if r in others:continue
        for s,w in others.items():
            for i in (0,mask):
                g.setdefault(s^i,{})[r^i]=(w,t)
                g.setdefault(r^i,{})[s^i]=(t,w)
        others[r]=t
    return g
def shortest(records,d,p):
    mask=(1<<(d+1))-1
    g=arcs(records,d,p)
    best=None
    for start in g:
        if start>mask//2:continue
        q=deque([(start,[])])
        seen={start}
        while q:
            r,path=q.popleft()
            if best and len(path)+1>=len(best):break
            for s,dates in g[r].items():
                if s in seen:continue
                way=path+[(r,s,*dates)]
                if s==start^mask:
                    best=way
                    q.clear()
                    break
                q.append((s,way))
                seen.add(s)
    return best

def test(records,d,p):
    # independent solver, one unknown per normalized record and one per phase
    g={}; vals={};k=1<<d
    for v,r in records:
        a=v%p; b=(~r if r>=k else r)
        key=(b&(k-1))+p
        for x,y in [(key,a),(a,key)]:
            g.setdefault(x,[]).append((y,r>>d))
    for s in g:
        if s in vals:continue
        q=[s]
        vals[s]=0
        for x in q:
            for y,b in g[x]:
                z=vals[x]^b
                if y in vals:
                    if vals[y]!=z:return True
                else:
                    vals[y]=z
                    q.append(y)
    return False
def through(R,d):
    for p in range(1,8193):
        if not test(R,d,p):return p-1
    assert False
if __name__=='__main__':
    seed=all_rows(8192);h,a=check(seed)
    print(len(h),len(a))
    for d in [1,2,3,4,5,6,7,8,10,12,16,20]:
        for start in [d-1,4096]:
            R=data(seed,h,d,start); p=through(R,d)
            print(d,start,len(R),through(data(seed,a,d,start),d),p,flush=True)
