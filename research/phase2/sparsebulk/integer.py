"""The final growth check uses only Python integers."""
import sys
A=[tuple(map(int,t.split())) for t in open(sys.argv[1])]
def apply(v):
    v=v+[0]
    return [v[x]+v[y] for x,y in A]
v=[1]*len(A)
assert len(v)==5425
p=q=1
for i in range(2501):
    if i%50==0 and all(1000*a<=1097*b for a,b in zip(apply(v),v)):
        print('supersolution power of I+A',i)
        break
    v=[x+y for x,y in zip(v,apply(v))]
else:raise ValueError('no upper weight')
u=[1]*len(v)
for m in range(3001):
    assert u[0]*q<=391*p
    if m==482:
        assert u[0]*q>390*p
        print('482 words',u[0])
    if m>=482 and m%25==0 and all(a*(v[0]*q)<=b*(391*p) for a,b in zip(u,v)):
        print('domination',m,'PASS')
        break
    u=apply(u)
    p*=1097
    q*=1000
else:raise ValueError('no domination')
