from itertools import product
def step(w):
    x='00'+w+'00'
    return ''.join(str(int(l) ^ (int(m)|int(r))) for l,m,r in zip(x,x[1:],x[2:]))
for bits in product('01',repeat=6):
    x=''.join(bits)
    y=step(x)[2:-2]
    if y in ('1010','0101'):
        assert x[0]!=y[0]
        print(x,'->',y)
x='1'
for t in range(1200):
    mismatches=[i for i,b in enumerate(x) if b!='10'[i%2]]
    d=[i for i in range(len(x)-1) if x[i]==x[i+1]]
    P=[0]+[i+1 for i in d]+[2*t+1]
    assert all(2*(b+1)<=5*(a+1) for a,b in zip(P,P[1:]))
    assert (t+1)*2**len(d) <= 5**len(d)
    assert (6*t+11)*2**len(mismatches) <= 11*5**len(mismatches)
    x=step(x)
print('all stripes and bounds passed on first 1200 rows')
