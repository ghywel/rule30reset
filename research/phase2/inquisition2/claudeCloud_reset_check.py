# claudeCloud_reset_check.py: the two candidate parents of a white-wall row merge exactly at reset words (ledger K112, Plate 3b).
# A reset word: a white cell (or the wall), a run of 1, 4, 7, ... black cells, a white cell, read outward from the wall.
# Checks on random rows that a merge exists iff a reset word exists, and where the merge sits.
import random
F=lambda y:(y>>1)^(y|(y<<1))
def parents(z, L):
    out=[]
    for y0 in (0,1):
        y=[y0]; prev=0
        for i in range(L):
            nxt=((z>>i)&1) ^ (y[i] | (y[i-1] if i>=1 else 0))
            y.append(nxt)
        out.append(y)
    return out
def merge_index(a,b):
    for i in range(1,len(a)):
        if a[i]==b[i] and a[i-1]==b[i-1]: return i   # agree from here on
    return None
def first_reset_end(z, L):
    bits=[(z>>i)&1 for i in range(L)]
    # reset word: white, run of r blacks with r%3==1, white (reading outward from the wall); white before may be the wall (index -1)
    b=[0]+bits   # index 0 = wall (white)
    i=0
    while i < len(b):
        if b[i]==0:
            j=i+1; r=0
            while j<len(b) and b[j]==1: r+=1; j+=1
            if r>0 and r%3==1 and j<len(b) and b[j]==0: return j-1  # index in z of the closing white
            i=j if j>i+1 else i+1
        else: i+=1
    return None
random.seed(5); agree=0; tot=0; mism=[]
for it in range(20000):
    L=random.randint(4,40); z=random.getrandbits(L)
    a,b=parents(z,L+4)
    m=merge_index(a,b); r=first_reset_end(z,L+4)
    tot+=1
    ok = (m is None and r is None) or (m is not None and r is not None)
    if ok: agree+=1
    elif len(mism)<5: mism.append((bin(z),m,r))
print("rows:",tot,"merge exists iff a reset word exists:",agree,"mismatches:",mism[:5])
# also: verify parent really maps to z under F with the wall
z=0b1011001; a,b=parents(z,12)
for y in (a,b):
    Y=sum(v<<i for i,v in enumerate(y)); print(bin(Y), bin(F(Y) & ((1<<7)-1)), bin(z))
from collections import Counter
c=Counter()
for it in range(20000):
    L=random.randint(4,40); z=random.getrandbits(L)
    a,b=parents(z,L+4); m=merge_index(a,b); r=first_reset_end(z,L+4)
    if m is not None: c[m-r]+=1
print("merge index minus closing-white index:",dict(c))
