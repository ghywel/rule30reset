"""Rule 30. Test the necessity of self-duality for exact one-bit decoding.
Pure Python 3. Run python3 observer.py (or give an upper depth as argument).
Only full Rule 30 histories here, not an arbitrarily driven half.
Launch at date 0, sites [-D,…,D] in ordinary left-to-right order.
The white endpoint v=D-1 has aligned vector (+1 now, -1 now,…,-D at date 0).
History = centre(0…D) and -1(0…D-2). No preceding observations assumed.
The cone contains every site needed for these bits. Every launch is legal.
"""
from collections import defaultdict
from itertools import product
import sys

def record(word, D):
    # A 2D+1 bit integer, most significant at the left edge.
    west = centre = diagonal = 0
    for j in range(D,0,-1):
        diagonal |= ((word >> (2*j)) & 1) << (D-j)
        centre = (centre << 1) | ((word >> j) & 1)
        if j == 1:
            break
        west = (west << 1) | ((word >> (j+1)) & 1)
        # Low 2j-1 output bits omit both boundary cells.
        word = ((word >> 2) ^ ((word >> 1) | word)) & ((1 << (2*j-1))-1)
    if centre & 1:
        return None
    east = word & 1
    next_centre = east ^ (word >> 2)
    return ((centre << 1) | next_centre,west), (east << D) | diagonal

def check(D):
    groups = defaultdict(dict)
    example = {}
    for word in range(1 << (2*D+1)):
        v = record(word,D)
        if v is None:
            continue
        history,x = v
        groups[history].setdefault(x,word)
        example.setdefault(x,(word,history))
    mask = (1 << (D+1))-1
    A = set(example)
    B = {x for x in A if (x^mask) in A}
    C = set()
    for inputs in groups.values():
        if len(inputs)>1:
            x,y = inputs
            assert x ^ y == mask
            C.update((x,y))
    assert C <= B
    print(D,len(A),len(B),len(C))
    if D < 8:
        assert B == C
    if D == 8:
        assert (len(A),len(B),len(C)) == (276,252,240)
        special = int('001010011',2)
        assert special in B-C
        def F(x):
            return 1 if x == special else x>>D
        assert F(special)==F(special^mask)
        assert all(F(x) != F(x^mask) for x in C)
        for x in (special,special^mask):
            word,(c,w)=example[x]
            print(f'  start {word:017b} centre {c:09b} priorWest {w:07b} aligned {x:09b} F {F(x)}')
        print('  extra reachable pairs:', ' '.join(f'{x:09b}/{x^mask:09b}' for x in sorted(B-C) if x<(x^mask)))


def blank(x):
    d=lambda j: (x>>(8-j)) & 1
    return d(2)!=d(3) and d(4)==d(5) and d(7)==d(8)

def preimages(row):
    for suffix in product((0,1),repeat=2):
        p=suffix
        for b in row[::-1]:
            p=(b^(p[0]|p[1]),)+p
        yield p

def certificate():
    # Under C(v)=0 and E(v)=C(v-1), only these v-1 rows on [-1,2] survive.
    start=[r for r in product((0,1),repeat=4)
           if r[0]==(r[1]|r[2]) and (r[2]|r[3])==0]
    assert start==[(0,0,0,0),(1,1,0,0)]
    rows=start
    counts=[len(rows)]
    for lag in range(2,8):
        rows=[p for r in rows for p in preimages(r)]
        # At v-j, the first bit of the new diagonal differs from its predecessor
        # iff the first two cells of the unpadded inverse row have nonzero OR.
        if lag in (2,4,7):
            rows=[p for p in rows if bool(p[0]|p[1])==(lag==2)]
        counts.append(len(rows))
    assert counts==[2,4,16,3,12,48,0]
    print('Surviving inverse rows, v-1 to v-7:',counts)

def any_test(signature):
    # Entries at index d-1 are the ORs at depths d. A short prefix
    # permits just those tests for which all inputs are available.
    z = ''.join(map(str,signature))
    return (z.startswith("110") or z[1:4]=="100"
            or (len(z)>=7 and ((z[1]+z[3]+z[6])=="100"
                or (z[:2]+z[4:7])=="11010")))


def direct():
    seen={}
    blanked=0
    extra=0
    all_skips=set()
    for w in range(1<<17):
        item=record(w,8)
        if item is None:continue
        (c,b),x=item
        seen[x]=w
        signature = [int(a!=b) for a,b in zip(f'{x:09b}'[1:],f'{x:09b}'[2:])]
        if any_test(signature):
            assert (x >> 8) != ((c >> 2) & 1)
            extra+=1
            all_skips.add(x)
        if blank(x):
            assert x>>8 != ((c>>2)&1)
            blanked+=1
    extra_pairs={x for x in all_skips if (x^511) in seen and x<256}
    print('Four tests combined:',extra,'launches,',len(extra_pairs),'pairs')
    assert (extra,len(extra_pairs)) == (4592,6)
    print('Blanked launch rows:',blanked)
    vectors=[x for x in seen if blank(x)]
    pairs=[x for x in sorted(vectors) if (x^511) in seen and x<256]
    print('Blanked white vectors:',len(vectors),'with',len(pairs),'antipodal pairs')
    print(' '.join(f'{x:09b}/{x^511:09b}' for x in pairs))
    assert (blanked,len(vectors),len(pairs)) == (700,14,4)
    for launch in (0b00000111101000100,0b10000111101000000):
        (c,b),x=record(launch,8)
        assert blank(x)
        print(f'Launch {launch:017b} aligned {x:09b} centre {c:09b} earlier west {b:07b}')

def seed():
    # Independent coordinate convention. Unbounded white exteriors, no wrap.
    rows = [{0}]
    for t in range(180):
        r = rows[-1]
        rows.append({j for j in range(-t-1, t+2)
                     if (j-1 in r) ^ (j in r or j+1 in r)})
    def bit(t, j):
        return int(j in rows[t])
    def window(s):
        c = [bit(s+i,0) for i in range(6)]
        w = [bit(s+i,-1) for i in range(5)]
        a = [bit(s+4,1)] + [bit(s+5-d,-d) for d in range(1,6)]
        return tuple(''.join(map(str, col)) for col in (c,w,a))
    assert window(3) == ('111001','00101','011010')
    assert window(28) == ('111001','00100','100101')
    skip = []
    for v in range(7,180):
        tests = [bit(v-d,-d) | bit(v-d,1-d) for d in (2,4,7)]
        if not bit(v,0) and tests == [1,0,0]:
            assert 1-bit(v-1,0) == bit(v,1)
            skip.append(v)
    extra=[]
    for v in range(3,180):
        signature = [bit(v-d,-d) | bit(v-d,1-d) for d in range(1,min(v,7)+1)]
        if not bit(v,0) and any_test(signature):
            assert 1-bit(v-1,0) == bit(v,1)
            extra.append(v)
    print('Four tests on seed, ticks 0 to 179:',extra)
    assert extra == [11,50,146,164,166,172,178]
    assert skip == [164,166]
    print('Seed windows:',window(3),window(28),'skips:',skip)


if __name__=="__main__":
    seed()
    print("D white-vectors complemented-vectors common-history-vectors")
    for D in range(1,int(sys.argv[1] if len(sys.argv)>1 else "8")+1):
        check(D)
    print("Three-comparison blanking rule (separate example)")
    certificate()
    direct()
