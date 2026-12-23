"""Check all one-step origins for an earlier history at the two first arrivals.
Store differences from the fixed reference, high end E at bit zero.
"""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

def step(x):
    return (x>>2) ^ (x | (x>>1))

def pre(y,X,E):
    # y is a difference from the post-step reference.
    # Choose the previous first two bits, then solve for the whole west.
    for mask in range(4):
        d=mask
        i=0
        while (y>>i) or ((d>>i)&3):
            if i>E-2:break
            a=(X>>i)&3
            v=(d>>i)&3
            bit=((y>>i)&1)^bool(a)^bool(a^v)
            d|=bit<<(i+2)
            i+=1
        if d.bit_length()<=E and step(X^d)==step(X)^y:
            yield d

def trace(f,B,T):
    w=[0]*(f+1)
    w[f-1]=B
    for j in range(f-2,-1,-1):
        x=w[j+2]
        w[j]=((x>>1)|((x&1)<<15))^(x|w[j+1])
    E=f-3
    ref=[int(''.join(str((x>>t)&1) for x in w[:E+1]),2) for t in range(16)]
    assert all(x>>E==1 and step(x)==ref[(i+1)%16] for i,x in enumerate(ref))
    date=T%16
    groups=defaultdict(set)
    for d in pre(1,ref[date-1],E):
        groups[E+1-d.bit_length()].add(d)
    print(f,'first checkpoint',T,'edge',E,'origins, full antecedents',
          [(j,len(s)) for j,s in sorted(groups.items())],flush=True)
    del groups[E]  # A stall contradicts first arrival.
    for j,ds in sorted(groups.items()):
        counts=[len(ds)]
        for n in range(2,34):
            x=ref[(T-n)%16]
            ds={d for y in ds for d in pre(y,x,E)}
            counts.append(len(ds))
            if not ds or len(ds)>50000:break
        print('from',j,'jump',E-j,'counts from depth 1',counts,
              'cap' if len(ds)>50000 else 'possible' if ds else 'excluded',flush=True)
        if j==E-1:assert ds

if __name__=='__main__':
    print('arrival.py',sha256(Path(__file__).read_bytes()).hexdigest())
    trace(53207,0x28c3,71109)
    trace(58286,0x6f74,77905)
