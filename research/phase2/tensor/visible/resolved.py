"""Exact resolved-date masks and runs. Standard Python 3, assertions enabled."""
from collections import deque, Counter
from itertools import product

def table(r):
    # A packed state consists of a ternary history, then j+1 live east bits.
    S=set(range(1<<(r+1)))
    for j in range(r,0,-1):
        nxt=set()
        for z in S:
            h=(3*(z>>(j+1)))<<j
            y=((z<<1)^(z|(z>>1)))&((1<<j)-1)
            nxt.add(h+((z&1)<<j)+y)
            nxt.add(h+(2<<j)+(y^1))
        S=nxt
    m={}
    for z in S:
        m[z>>1]=m.get(z>>1,0)|(1<<(z&1))
    return m

def literal(r):
    m={}
    for c in product((0,1),repeat=r):
        for east in product((0,1),repeat=r+1):
            h=0
            for bit in c:
                h=3*h+(2 if bit else east[0])
                x=(bit,)+east
                east=tuple(a^(b|d) for a,b,d in zip(x,x[1:],x[2:]))
            m[h]=m.get(h,0)|(1<<east[0])
    return m

def seed(n):
    a=1
    for t in range(n):
        z=a>>t
        yield 2 if z&1 else (z>>1)&1
        a=(a<<2)^((a<<1)|a)

def scan(r,Y,T):
    s=best=d=skip=required=0
    n=3**r
    for i,a in enumerate(Y):
        if i>=r:
            if a!=2:
                assert T[s]&(1<<a)
            if a==2 or T[s]!=3:
                d+=1
                if 24<=i<=179 and a!=2:skip+=1
                if d>best:best,end=d,i
            else:
                required+=1
                d=0
        s=(3*s+a)%n
    if r<=6:assert skip==[0,18,25,25,32,33,35][r]
    print(r,len(T),required,best,end-best+1,end,''.join(map(str,Y[end-best+1:end+1])))

def acyclic_nonconstant(r,T,cap=None):
    # Remove constant self loops, then prune sources. Cap < r restricts colour runs.
    n=3**r
    def allowed(s):
        if cap is None:return True
        prev=None
        for i in range(r):
            x=(s%3==2)
            cnt=cnt+1 if x==prev else 1
            if cnt>cap:return False
            prev=x
            s//=3
        return True
    g={s:[] for s in T if allowed(s)}
    deg=Counter()
    for s in g:
        for a in ([2] if T[s]==3 else [2,T[s]-1]):
            j=(3*s+a)%n
            assert j in T
            if j!=s and j in g:
                g[s].append(j)
                deg[j]+=1
    q=deque(i for i in g if not deg[i])
    while q:
        for j in g.pop(q.popleft()):
            deg[j]-=1
            if not deg[j]:q.append(j)
    return not g

def loop(r,T,h,words,cap=None):
    assert len(h)==r and int(h,3) in T
    for w in words:
        s=h
        for y in w:
            assert y=='2' or T[int(s,3)]==1<<int(y)
            s=s[1:]+y
        assert s==h
        if cap is not None:
            c=(h+w).replace('1','0').replace('2','1')
            assert '0'*(cap+1) not in c and '1'*(cap+1) not in c
    # Explicitly recover one eastern launch for the suffix.
    for x in range(1<<(r+1)):
        z=x
        for y in h:
            if y!='2' and int(y)!=z&1:break
            z=((z<<1)|(y=='2'))^(z|(z>>1))
        else:
            print('loop',h,*words,'launch from +1',format(x,'0%db'%(r+1))[::-1])
            return
    assert False

def main():
    Y=bytearray(seed(131072))
    print('memory contexts compulsory max_run start end ternary_run')
    for r in range(16):
        T=table(r)
        if r<=6:assert T==literal(r)
        if 1<=r<=8:assert acyclic_nonconstant(r,T)
        if 9<=r<=15:assert acyclic_nonconstant(r,T,5)
        if r==9:loop(r,T,'2'*9,['0'+'2'*9])
        if r==15:loop(r,T,'111111221111112',['21111112','0220111122111111221111112'],6)
        scan(r,Y,T)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    main()
