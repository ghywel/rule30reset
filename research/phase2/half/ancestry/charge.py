"""Scalar reconstruction from empty events, with exact finite counterexamples."""
from math import gcd

def step(x):
    return x ^ ((x<<1)|(x<<2))

def pop(x,n):
    for _ in range(n):
        yield x.bit_count()
        x=step(x)

def empty_counts(x):
    # Count 000 and 101 centres between the black endpoints.
    a,b,c=x>>2,x>>1,x
    return x.bit_length()-(a|b|c).bit_count(),(a&~b&c).bit_count()

def charge(x):
    u,v=empty_counts(x)
    return 3*u+v

def record(s,n):
    x=int(s,2)
    assert s[0]==s[-1]=='1'
    b,d,k=[],[],[]
    for t in range(n):
        w=len(s)+2*t
        assert x.bit_length()==w
        b.append(x.bit_count())
        d.append((d[-1] if d else 0)+2*b[-1]-w)
        if t+1<n:
            k.append(charge(x))
            x=step(x)
            assert 3*b[-1]+2*x.bit_count()+k[-1]==3*(w+2)
    return b,d,k

def read(w,n,b0,total,recent):
    # All compatible terminal populations from the congruences, ignoring dynamics.
    area=n*(w+n-1)
    end=w+2*n-2
    m,y=1,0
    for j,k in enumerate(recent):
        child=end-2*(len(recent)-1-j)
        m*=3
        y=(3*child-k-3*y)*pow(2,-1,m)%m
    residue=(total-3*(area-w)-2*b0)*2%5   # 3^{-1} = 2 mod 5
    y+=m*((residue-y)*pow(m,-1,5)%5)
    return range(y if y>=2 else y+5*m,end+1,5*m)

def comparison(h):
    # Two equal-width words, each of margin 1. A tie versus the smallest
    # nonzero difference possible at equal total charge and last h charges.
    assert h>=0
    n=h+3+(h+3)%2
    r=n-1
    delta=[0]*(n-h-2)+[(-2)**(h+1)]+[5*(-2)**(h-j)*3**j for j in range(h+1)]
    assert sum(delta)==3**(h+1)
    residual=delta.copy()
    def pair(gap):
        return ('1'+'0'*(gap-1)+'1').ljust(4*r+2,'0')
    def reserve(w):
        return w*(2*r)
    start='1'+''.join(map(reserve,['11100','0001','1','0']))+'0'*(2*r)
    # The first block has room to adjust the total by two in both histories.
    a,b=[start,pair(2*r-1)],[start,pair(2*r-1)]
    def adjust(p,q,copies):
        if copies<0:p,q,copies=q,p,-copies
        if copies:
            a.append(q*copies)
            b.append(p*copies)
            for j,(v,u) in enumerate(zip(pop(int(p,2),n),pop(int(q,2),n))):
                residual[j]-=copies*(v-u)
    for t in range(1,n):
        m,e=divmod(residual[t]+1,3)
        adjust(pair(2*r+1),pair(2*t-1),m)
        adjust(pair(2*t),pair(2*t-1),e-1)
        assert not any(residual[:t+1])
    for v in (a,b):v.append('01')
    def margins(v):return record(''.join(v),n)[1]
    d=margins(a)
    assert d[0]%2
    white=max(0,d[0]-1)
    black=max(0,1-d[0])
    for v in (a,b):
        # Insert into the middle of the uniform reserves.
        v[0]=v[0][:1+19*r]+'1'*black+v[0][1+19*r:]+'0'*white
    d=margins(a)
    assert d[0]==1
    if d[-1]%4:
        for v in (a,b):v[1]=pair(2*r)
        d=margins(a)
    assert d[-1]%4==0
    # p copies add 2n each, q copies remove 4(n-1) each.
    assert gcd(n//2,n-1)==1
    p=(-d[-1]//4)*pow(n//2,-1,n-1)%(n-1)
    q=(d[-1]//4+p*(n//2))//(n-1)
    extra=max(0,(-q+n//2-1)//(n//2))
    p+=extra*(n-1)
    q+=extra*(n//2)
    assert min(p,q)>=0 and d[-1]+2*n*p-4*(n-1)*q==0
    # Avoid earlier ties, preserving the common final adjustment.
    forbidden=set()
    for v in (a,b):
        z=margins(v)
        for j in range(2,n,2):
            base=z[j-1]+2*j*p-4*(j-1)*q
            if base%(2*(n-j))==0:forbidden.add(-base//(2*(n-j)))
    extra=next(i for i in range(n) if i not in forbidden)
    p+=extra*(n-1)
    q+=extra*(n//2)
    for v in (a,b):
        v[0]='1'+'11100'*(2*r+2*p)+'0001'*(2*r+p)+'1'*(2*r+black+2*q)+'0'*(4*r+white+2*q)
    x,y=''.join(a),''.join(b)
    w=len(x)
    assert len(y)==w
    u,d,k=record(x,n)
    v,e,l=record(y,n)
    assert d[0]==e[0]==1 and [j-i for i,j in zip(u,v)]==delta
    assert 0 not in d[:-1] and 0 not in e
    assert d[-1]==0 and e[-1]==2*3**(h+1)
    assert sum(k)==sum(l) and k[len(k)-h:]==l[len(l)-h:]
    options=read(w,n,u[0],sum(k),k[len(k)-h:])
    assert u[-1] in options and v[-1] in options
    for z,f in ((u,k),(v,l)):
        assert z[-1] in read(w,n,z[0],sum(f),f)
    print(h,n,w,d[-1],e[-1],sum(k),u[-1],v[-1])

def seed(n):
    x=1
    total=u_total=v_total=0
    k=[]
    d=0
    for i in range(n):
        b=x.bit_count()
        d+=2*b-2*i-1
        if i+1==n:break
        u,v=empty_counts(x)
        u_total+=u; v_total+=v
        q=3*u+v
        k.append(q)
        total+=q
        x=step(x)
        assert 3*b+2*x.bit_count()+q==3*(2*i+3)
    h=0
    while 5*3**h<=2*n-3:h+=1
    options=read(1,n,1,total,k[len(k)-h:])
    assert len(options)==1 and b==options[0]
    target=total+1-n*n//2
    assert 2*(3*n*n-1+3*b-total)==5*(d+n*n)
    print('seed',n,'000',u_total,'101',v_total,'total',total,'last',h,k[len(k)-h:],'B',b,'tie needs 3B',target,'D',d)

if __name__=='__main__':
    for p,events in (("1000111",(1,0)),("1010101",(0,3))):
        assert empty_counts(int(p,2))==events and record(p,2)[0]==[4,6]
    print('h n width D1 D2 total_K B1 B2')
    for h in range(10):comparison(h)
    seed(49170)
