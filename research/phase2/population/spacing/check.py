from itertools import product
from collections import Counter

def step(w):
    x='00'+w+'00'
    return ''.join('1' if (x[i]=='1') ^ (x[i+1:i+3]!='00') else '0' for i in range(len(w)+2))

def marks(w):
    return [1 if a==b=='1' else -1 if a==b=='0' else 0 for a,b in zip(w,w[1:])]

def evolve(marks):
    v=[-1,0]+marks+[0,-1]
    out=[]
    for l,c,r in zip(v,v[1:],v[2:]):
        d=abs(l)^(c==-1)^(r==-1)
        z=(l==1 and r!=-1) or (l==c==r==-1)
        out.append(d-2*z)
    return out

def decode(marks):
    bit=1
    out=[str(bit)]
    for b in marks:
        bit^=(b==0)
        out.append(str(bit))
    return ''.join(out)

def params(w):
    a=marks(w)
    e=w.count('1')-len(w)//2-1
    m=sum(map(abs,a))//2
    assert a.count(1)==m+e and a.count(-1)==m-e
    return e,m

def check(w):
    a=marks(w)
    assert w==decode(a)
    v=step(w)
    assert marks(v)==evolve(a)
    e,m=params(w)
    ne,nm=params(v)
    g=w.count('100')
    q=sum(w[i:i+4]=='1001' for i in range(len(w)))
    C=sum((w+'00')[i:i+4]=='1100' for i in range(len(w)))
    assert ne==1-m+2*g
    assert ne+e==1+q-sum(w[i:i+4]=="0000" for i in range(len(w)))
    assert nm==m+1+q-C
    assert nm>=max(1-e,(m+e+1)//2)
    assert 3*nm>=m+1
    return e,m,ne,nm

n=0
for t in range(10):
    counts=Counter()
    for patch in product('01',repeat=max(0,2*t-1)):
        w='1'+''.join(patch)+'1' if t else '1'
        e,m,ne,nm=check(w)
        if e==0: counts[ne+1]+=1
        n+=1
    print(t, min(counts), max(counts),sum(counts.values()))
    assert min(counts)==min(2,5-t)
    assert max(counts)==2+t//2
print('checks',n)
w='1'
for t in range(300):
    e,m,ne,nm=check(w)
    if e==0:print('balanced',t,m,ne+1,nm)
    w=step(w)
