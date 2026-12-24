"""Enumerate spacetime tori by the temporal clock. Invert all spatial phases."""
from fractions import Fraction
from collections import deque

def primitive(a):
    k=(a+a).find(a,1)
    return a[:k]

def canon(a):
    a=primitive(a)
    m=len(a)
    # Least rotation by pairwise elimination.
    i,j,k=0,1,0
    b=a+a
    while i<m and j<m and k<m:
        if b[i+k]==b[j+k]:
            k+=1
            continue
        if b[i+k]>b[j+k]:
            i+=k+1
            if i==j:i+=1
        else:
            j+=k+1
            if i==j:j+=1
        k=0
    u=min(i,j)
    return b[u:u+m]

def tick(x):
    return bytes(x[(i+1)%len(x)]^(x[i]|x[i-1]) for i in range(len(x)))

def parents(x):
    # At position i the state is (y[i-1],y[i]); after one spatial
    # period take all cyclic starting states, including expanded periods.
    for e in range(4):
        a,b=e//2,e%2
        z=bytearray()
        for j in range(3):
            for c in x:
                z.append(b)
                a,b=b,c^(a|b)
            if (a,b)==divmod(e,2):
                y=bytes(z)
                assert tick(y)==x*(j+1)
                yield canon(y)
                break

def tori(p):
    # Sideways pair, east then west. Once a state repeats, only the cycle
    # represents a full spatially periodic row.
    m=(1<<p)-1
    seen=bytearray(1<<(2*p))
    for s in range(len(seen)):
        if seen[s]:continue
        a=s
        path=[]
        while not seen[a]:
            seen[a]=1
            path.append(a)
            u,v=a>>p,a&m
            a=(v<<p)|(((v>>1)|((v&1)<<(p-1)))^(v|u))
        if seen[a]==1:
            loop=path[path.index(a):]
            x=bytes(v&1 for v in loop)
            assert len(primitive(x))==len(x)
            y=x
            for t in range(1,p+1):
                y=tick(y)
                if y==x:break
            assert p%t==0
            if t==p:yield canon(x)
        for i in path:seen[i]=2

def cycle(x):
    a=set()
    y=x
    while y not in a:
        a.add(y)
        y=canon(tick(y))
    assert y==x
    return a

def report(p,x):
    base=cycle(x)
    A=set(base)
    Q=deque((r,0) for r in sorted(base))
    depth=0
    while Q and len(A)<20000 and sum(map(len,A))<500000:
        a,depth=Q.popleft()
        for b in parents(a):
            if b not in A:
                A.add(b)
                Q.append((b,depth+1))
    live=[a for a in A if any(a)]
    f=lambda a:Fraction(sum(a),len(a))
    s=min(live,key=lambda a:(f(a),len(a),a)) if live else None
    print(p,'span',len(x),'min phase',min(map(f,base)),'back',len(A),depth,max(map(len,A)),
          'OPEN' if Q else 'CLOSED','min+',f(s) if s else '-',
          'sparse',[(len(a),sum(a)) for a in sorted(live) if 7*sum(a)<len(a)][:10],flush=True)
    return A

if __name__=='__main__':
    for p in range(1,11):
        left=set(tori(p))
        print('clock',p,'necklaces',len(left),flush=True)
        while left:
            x=min(left,key=lambda a:(len(a),a))
            left-=cycle(x)
            report(p,x)
