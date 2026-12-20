"""Exhaustive cross-check of the four-layer decoder on short observed bands."""
from collections import Counter
from functools import lru_cache


def triangular(x, k=1):
    for _ in range(k):
        x ^= (x >> 1) | (x >> 2)
    return x


def quotient(k):
    N = 4**k
    blocks = [triangular(2*r, k) & 1 for r in range(N)]
    for _ in range(N):
        ids = {}
        new = []
        for r, block in enumerate(blocks):
            a = (2*r | (triangular(2*r,k)&1)) % N
            key = (block, blocks[a], blocks[a^1])
            new.append(ids.setdefault(key, len(ids)))
        if blocks == new:
            return blocks
        blocks = new
    raise AssertionError


four = quotient(4)
three = quotient(3)
one = quotient(1)


@lru_cache(None)
def lookup(states):
    raw = [r for r in range(256) if four[r] in states]
    classes = {one[triangular(r,3)&3] for r in raw}
    if len(classes)==1:
        keep = {three[r&63] for r in raw}
        fill = frozenset(four[r] for r in range(256) if three[triangular(r)&63] in keep)
        return triangular(raw[0],3)&3, fill
    return None, [frozenset(four[(2*r | ((triangular(2*r,4)^letter)&1))%256]
                            for r in raw) for letter in range(2)]


def decode(x,n):
    states=frozenset(four)
    seen=[]
    while n:
        carry,target=lookup(states)
        if carry is None:
            states=target[(x>>(n-1))&1]
            x%=1<<(n-1)
        else:
            for i in range(n-1,-1,-1):
                bit=((x>>i)&1)^(carry!=0)
                carry=((carry&1)<<1)|bit
                x=(x&~(1<<i))|(bit<<i)
            seen.append(x&1)
            x>>=1
            states=target
        n-=1
    return tuple(seen)


def check(n):
    totals=Counter()
    for bits in range(1<<n):
        labels=decode(bits,n)
        k=len(labels)
        totals[labels]+=1
        # For each possible far-end register, reconstruct the oldest row by
        # k-step triangular inversion. Evolve this entire cone by a separate
        # physical rule. All k ancestral centre bits must match the decoder.
        for final in range(4**k):
            cells=[(final>>i)&1 for i in range(2*k)]
            for j in range(n-1,-1,-1):
                u=sum(a<<(i+1) for i,a in enumerate(cells[:2*k]))
                cells.insert(0,(triangular(u,k)^(bits>>j))&1)
            for i in range(k-1,-1,-1):
                assert cells[i]==labels[i]
                cells=[a^(b|c) for a,b,c in zip(cells,cells[1:],cells[2:])]
            assert cells==[(bits>>i)&1 for i in range(n)]
    for label,tally in totals.items():
        assert tally==totals[(0,)*len(label)]
    print(n,sorted((len(k),v<<len(k)) for k,v in totals.items() if not any(k)))


for size in range(1,17):
    check(size)
