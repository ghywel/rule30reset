"""Cross-check torus catalogue, positive joins and individual extremizers."""
from pathlib import Path
import numpy as np
from ancestry import tori,canon,cycle,parents
from rings import reps

def rule(a,b,c):return (30>>(4*a+2*b+c))&1

def bitrow(x,n):return [(x>>i)&1 for i in range(n)]

def tick(x):return [rule(a,b,c) for a,b,c in zip(x[1:]+x[:1],x,x[-1:]+x[:-1])]

def trajectory(x):
    seen={}
    while bytes(x) not in seen:
        seen[bytes(x)]=len(seen)
        x=tick(x)
    return seen[bytes(x)],len(seen)-seen[bytes(x)],canon(bytes(x))

def necklaces(p):
    # Previous column in the high half here. Find cycles by repeatedly
    # deleting vertices with indegree zero, independently of the DFS.
    m=(1<<p)-1
    s=np.arange(1<<(2*p))
    a,b=s&m,s>>p
    z=((a>>1)|((a&1)<<(p-1)))^(a|b)
    f=(a<<p)|z
    g=np.bincount(f,minlength=len(f))
    stack=np.nonzero(g==0)[0].tolist()
    while stack:
        i=stack.pop()
        j=f[i]
        g[j]-=1
        if g[j]==0:stack.append(int(j))
    rem=set(map(int,np.nonzero(g)[0]))
    out=set()
    while rem:
        x=next(iter(rem))
        word=[]
        while x in rem:
            rem.remove(x)
            word.append(x&1)
            x=int(f[x])
        t,k,u=trajectory(word)
        assert t==0 and p%k==0
        if k==p:out.add(u)
    return out

def gvalid(x,t):
    return (not x[0] if t==0 else bool(x[t]) if t%2 else bool(x[t] or x[t-2]))

def prove_yes(p,n,z,k,g,period,seed):
    # Simulate finite table right up to the first and last wrap, with an
    # independent initial periodic extension to test both seams.
    M=len(g)
    L=k+3*period+M+5
    row=[int(seed[i if i<k else k+(i-k)%period]) for i in range(L)]
    old=[]
    for t in range(M+1):
        assert all(row[j]==row[j+period] for j in range(k,len(row)-period))
        old.append(row)
        row=[rule(row[j+1],row[j],row[j-1] if j else 0) for j in range(len(row)-1)]
    assert old[M]==old[2][:len(old[M])]
    assert [a[0] for a in old[:M]]==list(map(int,g))
    trace=list(map(int,g+g[2:]*2))
    assert all(gvalid(trace,t) for t in range(len(trace)))
    t,q,u=trajectory(old[0][k:k+period])
    assert q==p and len(u)==n and min(cycle(u))==bytes(bitrow(z,n))

def main():
    for p in range(1,11):
        found=necklaces(p)
        assert found==set(tori(p))
        print('clock',p,'least spatial periods',sorted(map(len,found)))
        for x in found:
            if p in (6,7,10) or (p,len(x)) in [(1,2),(9,135)]:
                assert set(parents(x))<=found and 7*sum(x)>len(x)
    for l in Path('clocks.txt').read_text().splitlines():
        if ' YES ' in l:
            _,p,n,x,_,k,g,r,s=l.split()
            prove_yes(int(p),int(n),int(x),int(k),g,int(r),s)
    print('positive joins PASS')
    for n,x in reps():
        t,p,u=trajectory(bitrow(x,n))
        print('input',n,x,'pre/P',t,p,'least span',len(u))
        if n in (16,20):
            assert u in cycle(trajectory(bitrow(1,10 if n==20 else 8))[2])
    # The known seven-spike G row and a failing sparse witness per row.
    a=[int(i in (2,4) or i%7==1) for i in range(70)]
    rows=[a]
    for t in range(9):
        x=rows[-1]
        rows.append([rule(x[i+1],v,x[i-1] if i else 0) for i,v in enumerate(x[:-1])])
    assert rows[9]==rows[1][:len(rows[9])]
    assert all(r[8:-7]==r[15:] for r in rows)
    g=[r[0] for r in rows[:9]]+[r[0] for r in rows[1:9]]*2
    assert all(gvalid(g,i) for i in range(len(g)))
    for l in Path('allspacings.txt').read_text().splitlines()[1:]:
        r,_,_,_,best,_,w=l.split()
        assert w[40:].count('1')==int(r) and len(w)-40>7*int(r)
        x=list(map(int,w+w[40:]*20))
        trace=[]
        for i in range(int(best)+1):
            trace.append(x[0])
            assert gvalid(trace,i)==(i<int(best))
            x=[rule(x[j+1],v,x[j-1] if j else 0) for j,v in enumerate(x[:-1])]
    print('seven control and seven sharp examples PASS')

if __name__=='__main__':main()
