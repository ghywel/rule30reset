"""Step through forced dyadic orders, with independent controls. Python 3.9+."""
from math import gcd, lcm

def stride(n):
    # Largest prefix lcm not exceeding n. Some prefixes have the same lcm.
    h=1
    for j in range(2,n+2):
        candidate=lcm(h,j)
        if candidate>n: return h
        h=candidate
    raise AssertionError

def rows(stop):
    # Current centre is bit t of the packed row.
    C=[]; W=[]; Y=[]; E=[]
    row=1
    for t in range(stop+1):
        c=row>>t&1
        e=row>>(t+1)&1
        w=(row<<1)>>t&1
        if t: assert c==W[-1]^Y[-1]
        C.append(c); W.append(w); Y.append(c|e); E.append(e)
        row=(row<<2)^((row<<1)|row)
    return C,W,Y,E

def xor_windows(x,M,h,end):
    """XOR along each progression. Difference of two successive windows."""
    b=[0]*(end+1)
    for t in range(min(h,end+1)):
        b[t]=sum(x[t+j*h] for j in range(M))&1
    for t in range(h,end+1):
        b[t]=b[t-h]^x[t-h]^x[t+(M-1)*h]
    return b

def sample(x,M,h,t):
    return x[t:t+M*h:h]

def witness(word):
    """Return a nontrivial factor of the reduced denominator with new order."""
    M=len(word)
    assert M>=2 and M&(M-1)==0 and sum(word)%2==1
    r=M//2
    assert word[:r]!=word[r:]
    B=int(''.join(map(str,word)),2)
    F=(1<<r)+1
    new=F//gcd(B,F)
    D=((1<<M)-1)//gcd(B,(1<<M)-1)
    assert D%new==0 and new>1 and pow(2,r,new)==new-1
    return new

def prime(f):
    # Trial division is only used here on values at most 2^32+1.
    q=3
    while q*q<=f:
        if f%q==0: return q
        q+=2
    return f

def scan(n,C,W,Y):
    M=1<<n; h=stride(n); H=M*h
    following=2*M*stride(n+1)
    end=n+following+h
    words=(C[1:],W,Y)
    bits=[xor_windows(x,M,h,end) for x in words]
    counts=[0]*4
    first=[None]*4
    for a in range(n,end+1):
        c,w,y=[v[a] for v in bits]
        assert c==w^y
        k=w+2*y  # 0 none, 1 C+ and W, 2 C+ and Y, 3 W and Y
        counts[k]+=1
        if first[k] is None:
            first[k]=a
            for x,p in zip(words,(c,w,y)):
                s=sample(x,M,h,a)
                assert len(s)==M and p==sum(s)%2
                if p:
                    new=witness(s)
                    if n<=6:
                        q=prime(new)
                        assert (q-1)%M==0 and pow(2,M//2,q)==q-1
    assert any(a is not None and a<=2*n+H+h+1 for a in first[1:])
    print(n,h,H,end+H-h+1,*counts,*first[1:])
    if n<=6:
        a=min(i for i in first[1:] if i is not None)
        pairs=[(name,prime(witness(sample(x,M,h,a)))) for x,name,b
               in zip(words,('C+','W','Y'),bits) if b[a]]
        assert len(pairs)==2
        print('  tick',a,'   '.join('%s q=%d'%pair for pair in pairs))

def centre_primes(C):
    assert C[3:6]==[1,1,1]
    for start,end in [(5,2147483647),(11,178481)]:
        p=start
        for _ in range(2):
            word=C[p:2*p]
            B=int(''.join(map(str,word)),2)
            m=(1<<p)-1
            assert 0<B<m
            g=gcd(m,B)
            q=prime(m//g)
            assert q==m//g and q>=2*p+1 and pow(2,p,q)==1
            print('prime step',p,'to',q,'from',''.join(map(str,word)),
                  'cancelled',g,'numerator',B//g)
            p=q
        assert p==end

def controls(N,C,W,Y,E):
    # A periodic centre control (pure sequence). Removing the stride fails.
    test=[int(t%3==0) for t in range(len(C))]
    for n in range(1,N+1):
        M=1<<n; h=stride(n)
        assert any(xor_windows(test,M,1,n+2)[n:])
        if n>=6: assert not any(xor_windows(test,M,h,n+2)[n:])
    # Mask matters. The actual east need not match the masked east at black.
    assert any(a!=b for a,b in zip(E,Y))
    # Smaller windows, multiple cutoffs, direct parity versus rolling update.
    for n in range(1,7):
        for h in [1,2,3,5,7]:
            M=1<<n
            for S in [0,11,98]:
                end=2*S+M*h+h+1
                p=[xor_windows(x,M,h,end) for x in (C[1:],W,Y)]
                assert any(any(f[S:]) for f in p)
                for x,b in zip((C[1:],W,Y),p):
                    assert all(b[t]==sum(sample(x,M,h,t))%2 for t in range(S,end+1))
    print('Period-three control and 90 direct window checks passed.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Assertions required")
    N=10
    T=N+1+(1<<N)*(stride(N)+2*stride(N+1))
    C,W,Y,E=rows(T)
    print('n stride lag last_tick zero C+W C+Y WY first_C+W first_C+Y first_WY')
    for n in range(1,N+1):
        scan(n,C,W,Y)
    controls(N,C,W,Y,E)
    centre_primes(C)
