"""Independent finite checks. No packages required."""
import sys
from pathlib import Path

def local(n):
    # A synthetic centre equation, not a Rule 30 evolution.
    c,w,y=[],[],[]
    for k in range(n):
        z=int(k>0 and k&(k-1)==0)
        c.extend((0,0,z))
        w.extend((z,0,z))
        y.extend((z,z,z))
    for t in range(len(c)-1):
        assert c[t]<=y[t] and c[t+1]==(w[t]^y[t])
    # On a common starting phase the first whole block mismatch is hidden.
    # A start inside a block can also depend on its first source bit.
    for a in range(0,len(c)-1):
        if a%3==0:
            assert c[a+1]==0
        elif a%3==1:
            assert c[a+1]==w[a-1]
        else:
            assert c[a+1]==0
    print('Local centre equation checked for',n,'blocks')

def witness(c,w,s):
    # Check against every earlier date directly, independent of prefix trees.
    matched=0
    for t in range(s):
        i=0
        while c[t+i]==c[s+i]:
            if i: assert w[t+i-1]==w[s+i-1]
            i+=1
        matched=max(matched,i)
    print('Earlier comparisons',s,'largest centre prefix',matched)
    return matched

def rank(c,w,b,depth):
    # Count backwards. A joint prefix is an interleaved pair of integers.
    # The first position carries only C. Subsequent positions carry C then W.
    keys=[]
    for i in range(b):
        x,y=0,0
        for j in range(depth):
            x=4*x+2*int(c[i+j+1])
            y=4*y+int(w[i+j])
        keys.append((int(c[i])<<(2*depth)) + x+y)
    counts=dict.fromkeys(keys,1)
    assert len(counts)==b
    for j in range(2*depth+1):
        parents={}
        for key,val in counts.items():
            p=key>>1
            if j%2==0 and j<2*depth: parents[p]=max(val,parents.get(p,0))
            else: parents[p]=parents.get(p,0)+val
        counts=parents
    return counts[0]

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    local(2049)
    data=Path(sys.argv[1]).read_bytes().splitlines()
    c=bytes(x[0]-48 for x in data)
    w=bytes(x[1]-48 for x in data)
    assert len(c)==1048576
    assert witness(c,w,1046395)==22
    for row in Path('choices.txt').read_text().splitlines()[1:]:
        b,r,d=map(int,row.split()[:3])
        if b<=65536:
            assert rank(c,w,b,d)==r
    print('Bottom-up check through 65536 passed')
    from itertools import combinations
    starts=list(map(int,Path('stretches.txt').read_text().splitlines()[-1].split()[1:]))
    assert len(starts)==len(set(starts))==24
    offsets={}
    for s,t in combinations(starts,2):
        k=0
        while c[s+k]==c[t+k]:
            k+=1
        assert k>=3 and c[s+k-3:s+k]==bytes([0,0,1])
        assert w[s:s+k-1]==w[t:t+k-1] and w[s+k-1]!=w[t+k-1]
        offsets[k-1]=offsets.get(k-1,0)+1
    print('All 276 pairs split on 001',sorted(offsets.items()))
