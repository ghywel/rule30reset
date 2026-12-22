"""Exact finite controls for the half study. Run python3 -I check.py without -O."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, comb

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def carry_threshold(p, q):
    return min(max(F(j, q), F(q-j, p)) for j in range(q))


def possible(p, q, g, h):
    # Intersect x in [g,g+h) with the preimages of [u,u+h).
    return [u for u in range(p*g//q, p*(g+1)//q + 1)
            if max(g, F(q*u,p)) < min(g+h,F(q,p)*(u+h))]


cases = 0
for p in range(2, 49):
    for q in range(1, p):
        if gcd(p,q) > 1:
            continue
        h=carry_threshold(p,q)
        assert (h == F(1,2)) == (p==q+1)
        assert h <= F(1,2)
        assert all(len(possible(p,q,g,h))<=1 for g in range(q))
        assert any(len(possible(p,q,g,h+F(1,10**6)))>1 for g in range(q))
        cases+=1
print('Local guard, coprime p/q through p=48:', cases)


def bit(a,b,c):
    return int('00011110'[4*a+2*b+c])


def step(row):
    x=(0,0)+row+(0,0)
    return tuple(bit(a,b,c) for a,b,c in zip(x,x[1:],x[2:]))


def apex(row):
    while len(row)>1:
        row=step(row)[2:-2]
    return row[0]


def shifts(row):
    return [sum(a!=b for a,b in zip(row,row[k:]+row[:k])) for k in range(1,len(row))]


def corr(row):
    return [sum(a*b for a,b in zip(row,row[k:])) for k in range(1,len(row))]


def bits(text):
    return tuple(map(int,text))


for t in range(7):
    words=list(product((0,1),repeat=2*t+1))
    f=[apex(row) for row in words]
    n=len(f)//2
    assert all(x+y==1 for x,y in zip(f,f[n:]))
    failures=sum(x+y!=1 for x,y in zip(f,f[::-1]))
    assert (failures==0)==(t==0)
    if t==1:
        assert f==list(bits('01111000'))
        assert [f[i]-f[i-1] for i in range(8)]==[0,1,0,0,0,-1,0,0]
    if t<=2:
        print('Apex black by input weight, t', t, [sum(z for z,w in zip(f,words) if sum(w)==j) for j in range(2*t+2)])
    print('Depth, cones, failures of reflection:',t,2*n,failures)


for w in ['10101','11001','1010101','1100011','1100101']:
    print(w,shifts(bits(w)))
for w in ['1001010100111','1010110100011']:
    x=bits(w)
    assert corr(x)==[2,3,2,2,3,1,3,1,1,1,1,1]
    print(w, shifts(x), ''.join(map(str,step(x))),sum(step(x)))
assert sum(step(bits('1001010100111')))==11
assert sum(step(bits('1010110100011')))==9

total=0
for t in range(1,9):
    n=2*t+1
    gains=Counter()
    for w in product((0,1),repeat=n):
        b=sum(w)
        d=shifts(w)
        assert sum(d)==2*b*(n-b)
        assert sum(d) <= (t+1)*(n-1)
        assert (sum(d)==(t+1)*(n-1)) == (abs(2*b-n)==1)
        a=corr(w)
        trip=sum(w[i]*w[i+1]*w[i+2] for i in range(n-2))
        gain=sum(step(w))-b
        assert gain==2*b-3*a[0]-2*a[1]+2*trip
        if w[0]==w[-1]==1 and b==t+1:
            gains[gain]+=1
        total+=1
    avg=F(sum(k*v for k,v in gains.items()),sum(gains.values()))
    assert avg==(2+F(t,2*t-1) if t>=2 else 2)
    print('t, balanced black-ended words, exact mean gain:',t,sum(gains.values()),avg)
print('Odd lengths 3 to 17, all words:',total)


# Arithmetic in Q[sqrt(2)] with pairs (a,b) representing a+b*sqrt(2).
def mul(u,v):
    a,b=u
    c,d=v
    return (a*c+2*b*d,a*d+b*c)


def probability(width,accept):
    a=b=0
    for word in product((0,1),repeat=width):
        if not accept(word):
            continue
        z=(1,0)
        for x in word:
            z=mul(z, (1,-F(1,2)) if x else (0,F(1,2)))
        a+=z[0]
        b+=z[1]
    return a,b


assert probability(3,apex)==(F(1,2),0)
assert probability(4,lambda w:apex(w[:3]) and apex(w[1:]))==(1,-F(1,2))
assert probability(5,apex)==(-1,1)
print('Biased coin, exact in Q[sqrt(2)]: 1/2, 1-1/sqrt(2), sqrt(2)-1')


def order(n,p):
    c=0
    while n%p==0:
        c+=1
        n//=p
    return c


word=(1,)
for t in range(8):
    number=int(''.join(map(str,word)),2)
    assert (number>>t)%2==word[t]
    assert order(comb(2*number,number),2)==sum(word)
    word=step(word)
print('Centre digit and valuation of the central binomial coefficient through t=7 agree.')

def ring(w):
    return tuple(bit(w[i-1],w[i],w[(i+1)%len(w)]) for i in range(len(w)))


a='100100101001111'
b='101101101000011'
for k in [1,2,3,8,24]:
    x=bits('0'.join([a]*k))
    y=bits('0'.join([b]*k))
    assert len(x)==len(y)==16*k-1 and sum(x)==sum(y)==8*k
    assert corr(x)==corr(y) and shifts(x)==shifts(y)
    assert sum(step(x))==11*k+2 and sum(step(y))==7*k+2
    print('Open copies, width, two child counts:',k,len(x),sum(step(x)),sum(step(y)))
    u=bits('0'*k+'011'*k)
    v=tuple(1-i for i in u)
    assert shifts(u)==shifts(v)
    print('Complementary rings, width, two child counts:',len(u),sum(ring(u)),sum(ring(v)))


assert shifts(bits(a+'0'))==shifts(bits(b+'0'))
for row in [bits(a+'0'),bits(b+'0')]:
    seen={}
    orbit=[]
    while row not in seen:
        seen[row]=len(orbit)
        orbit.append(row)
        row=ring(row)
    start=seen[row]
    cycle=orbit[start:]
    rates=set(F(sum(c),len(cycle)) for c in zip(*cycle))
    assert len(rates)==1
    print('Ring, start, period, temporal share per column:',
          ''.join(map(str,orbit[0])),start,len(cycle),rates.pop())


for n in range(1,4097):
    s=int(n%2==1)+int(n%4 in (1,2))
    for j in range(2,n.bit_length()+2):
        s+=int(1<=(n>>(j-2))%8<5)
    assert s==sum(step(bits(bin(n)[2:])))
print('One-tick digit decomposition on all integers 1 to 4096 agrees.')
