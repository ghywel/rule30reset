"""The 49,170-row miss, tested with overlap counts. Python 3.10+, assertions on."""
from collections import Counter
from math import gcd

N=49170

def step(x):
    return x ^ ((x<<1)|(x<<2))

def histogram(s,r):
    return Counter(s[j:j+r] for j in range(len(s)-r+1))

def negabinary(x):
    # Toggle the sign of odd powers of two in the binary expansion.
    alternating=((1<<(x.bit_length()+(x.bit_length()%2)))-1)//3
    return (x&alternating)-(x&~alternating)

def isolated(x):
    return x & ~(x<<1) & (x<<2)

def verify_exchange(x,k,cuts,r=20,centre=True):
    s=bin(x)[2:]
    i,p,j,q=cuts
    assert s[i:i+r-1]==s[j:j+r-1] and s[p:p+r-1]==s[q:q+r-1]
    modified=s[:i]+s[j:q]+s[p:j]+s[i:p]+s[q:]
    assert len(s)==len(modified)
    g=gcd(j-i,q-p)
    def inventory(z):
        return Counter((u%g,z[u:u+r]) for u in range(len(z)-r+1))
    assert inventory(s)==inventory(modified)
    assert s[:r-1]==modified[:r-1] and s[1-r:]==modified[1-r:]
    y=int(modified,2)
    east=len(s)-q
    modulus=(1<<east)*abs((-2)**g-1)
    error=negabinary(y)-negabinary(x)
    assert error!=0 and error%modulus==0
    assert (negabinary(isolated(y))-negabinary(isolated(x)))%modulus==0
    common=0
    while s[common]==modified[common]:common+=1
    print('k',k,'width',len(s),'common west',common,'changed',(x^y).bit_count(),
          'r',r,'g',g,'east',east)
    def triple_counts(x):
        s=bin(x)[2:]
        return histogram(s,3)
    predicted=negabinary(x)
    for t in range(k):
        if centre:assert not ((x^y)>>(N-1-k+t))&1
        assert x.bit_count()==y.bit_count()
        assert x.bit_length()==y.bit_length()==len(s)+2*t
        changes=triple_counts(y)
        changes.subtract(triple_counts(x))
        if t==k-1:
            assert +changes=={'001':1,'100':1} and -changes=={'000':1,'101':1}
        elif t==k-2 and r in (22,26,30):
            assert +changes=={'110':1,'011':1} and -changes=={'111':1,'010':1}
        else:
            assert not (+changes or -changes)
        assert negabinary(step(y))==3*negabinary(y)-2*negabinary(isolated(y))
        predicted=3*predicted-2*negabinary(isolated(y))
        x=step(x)
        y=step(y)
    assert negabinary(y)-predicted==3**k*error
    if centre:assert not ((x^y)>>(N-1))&1
    assert (x.bit_count(),y.bit_count())==(49275,49277)
    print('final populations',x.bit_count(),y.bit_count())

def final_cell(w):
    assert len(w)==23
    x=int(w.replace('L','0').replace('R','0'),2)
    for _ in range(11):
        x=(x>>2)^((x>>1)|x)
    return x&1

def upper(x):
    s=bin(x)[2:]
    assert len(s)==98317
    pre,suf=s[:20],s[-20:]
    assert pre!=suf
    counts=histogram(s,21)
    # The directed path of overlapping 21-words has distinct endpoints.
    balance=Counter()
    for w,n in counts.items():
        balance[w[:-1]]+=n
        balance[w[1:]]-=n
    assert +balance=={pre:1} and -balance=={suf:1}
    # This forces exactly one white run of length >=20, of length 24.
    assert counts['1'+'0'*20]==1 and counts['0'*21]==4
    padded='L'*22+s+'R'*22
    C=histogram(padded,21)
    # All candidate middles of length 21 and 20 are known.
    # Use only C and the guard convention hereafter.
    def allowed(w):
        return (all(w[i:i+21] in C for i in range(len(w)-20))
                and w not in ('1'+'0'*20+'1','1'+'0'*21+'1'))
    def split(length,centres,value):
        left,right={},{}
        exceptional=[]
        both=0
        for c in centres:
            L=[a for a in '01LR' if allowed(a+c)]
            R=[b for b in '01LR' if allowed(c+b)]
            if not L or not R:continue
            if len(L)>1 and len(R)>1:both+=1
            # In both exceptional cases the only missing pair is (1,1).
            a,b=L[0],R[0]
            assert all(allowed(z+c+b) for z in L) and all(allowed(a+c+z) for z in R)
            for z in L:left[z+c]=value(z+c+b)
            for z in R:right[c+z]=value(a+c+z)-value(a+c+b)
            for z in L:
                for v in R:
                    w=z+c+v
                    if not allowed(w):
                        exceptional.append(w)
                        continue
                    assert value(w)==left[z+c]+right[c+v]
        assert exceptional==['1'+'0'*(length-2)+'1']
        print('length',length,'two-sided alternatives',both,'excluded',exceptional)
        def total(w):
            return left.get(w,0)+right.get(w,0)
        return total,left['R'*(length-1)]+right['L'*(length-1)]
    f22,e22=split(23,C,final_cell)
    c20={w[:20] for w in C}|{w[1:] for w in C}
    f21,e21=split(22,c20,f22)
    prediction=sum(n*f21(w) for w,n in C.items())-e22-e21
    assert prediction==49275
    print('forced terminal population',prediction)

if __name__=='__main__':
    x=1
    d=0
    for t in range(N):
        d+=2*x.bit_count()-(2*t+1)
        if t==N-21:
            verify_exchange(x,20,(14536,24224,43236,49170),30,False)
            verify_exchange(x,20,(56023,82271,86573,94559),26)
        if t==N-18:
            verify_exchange(x,17,(14479,14542,54436,54499),22)
        if t==N-14:
            verify_exchange(x,13,(57267,68838,79245,90816),20)
        if t==N-12:
            upper(x)
            verify_exchange(x,11,(46755,59403,78556,78583),20,False)
        if t==N-11:
            verify_exchange(x,10,(81520,84135,84232,84446))
        if t==N-2:assert d==-215
        if t<N-1:assert d!=0
        x=step(x)
    assert d==-4
