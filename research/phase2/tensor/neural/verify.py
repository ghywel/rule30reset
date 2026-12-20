"""Independent scalar reconstruction and forward replay on short histories."""
from itertools import product
from random import Random

def invert(trace):
    # Right half with +1 at its low end. First collect the two columns 0,+1.
    east = right = now = 0
    for t,bit in enumerate(trace):
        now |= bit << t
        right |= (east&1) << t
        east = ((east<<1)|bit) ^ (east | (east>>1))
    west = []
    for _ in range(1,len(trace)):
        # Time runs up a word. W(t) = C(t+1) xor (C(t) or E(t)).
        right, now = now, (now>>1) ^ (now|right)
        west.append(now&1)
    return tuple(west)

def play(west):
    row = list(reversed(west)) + [1] + [0]*len(west)
    trace = [1]
    while len(row)>1:
        row = [l ^ (c | r) for l,c,r in zip(row,row[1:],row[2:])]
        trace.append(row[len(row)//2])
    return tuple(trace)

def verify():
    cases=0
    for k in range(11):
        single = play((0,)*k)
        seen=set()
        for word in product((0,1), repeat=k):
            trace=(1,)+word
            west=invert(trace)
            assert play(west)==trace
            first=next((j for j,bit in enumerate(west,1) if bit),None)
            assert first==next((j for j in range(1,k+1) if single[j]!=trace[j]),None)
            seen.add(west)
            cases+=1
        assert len(seen)==2**k
    assert invert(tuple(map(int,'11011011101110111')))==tuple(
        int(i in (5,7,9,10,14)) for i in range(1,17))
    rng=Random(306)
    for _ in range(128):
        a=tuple(rng.randrange(2) for _ in range(64))
        k=rng.randrange(len(a))
        b=a[:k]+(1-a[k],)+tuple(rng.randrange(2) for _ in range(63-k))
        s,t=play(a),play(b)
        assert s[:k+1]==t[:k+1] and s[k+1]!=t[k+1]
        assert (invert(s),invert(t))==(a,b)
    print(cases,'traces through 11 ticks, R299 example and 128 random pairs passed')

if __name__=='__main__':
    verify()
