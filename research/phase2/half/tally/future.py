"""Bound uncomputed rows using fixed periodic strips and five-row local extrema."""
import sys
import numpy as np
if not __debug__:
    raise SystemExit("enable assertions")

def build(k):
    # For the k outputs at one western depth we need 2(k-1) previous
    # initial bits and the next bit. Newest bits occupy the low positions.
    r=2*(k-1)
    size=1<<r
    def weight(w):
        score=0
        for j in range(k):
            score+=2*(w&1)-1
            w=(w>>2)^((w>>1)|w)
        return score
    step=[[(w%size,weight(w)) for w in (2*s,2*s+1)] for s in range(size)]
    # Each earlier row has exterior white sites at the right of the
    # common rectangle. The final correction is k(k-1) to the signed score.
    # A suffix of width w starts with w-1 free bits, then final black, then r zeros.
    def tail(s):
        j,v=step[s][1]
        for _ in range(r):
            j,x=step[j][0]
            v+=x
        return v+k*(k-1)
    V=tuple(tail(s) for s in range(size))
    seen,vals={},[]
    for i in range(1000):
        b=max(V)
        key=tuple(x-b for x in V)
        if key in seen:
            start=seen[key]
            break
        seen[key]=i
        vals.append(b)
        V=tuple(max(x+V[j] for j,x in row) for row in step)
    else: raise AssertionError("no recurrence")
    p=i-start
    delta=b-vals[start]
    print('height',k,'states',size,'first width',start+1,'period',p,'gain',delta,
          'widths 1 through',i,vals)
    def cap(w):
        assert w>0
        q=max(0,(w-1-start)//p)
        return vals[w-1-q*p]+q*delta
    return cap

caps=[None]+[build(k) for k in range(1,6)]
# Independent enumeration in ordinary coordinates, rightmost initial
# bit black. Discard the first r western sites at every tick.
for k in range(1,6):
    r=2*(k-1)
    for w in range(1,8):
        def direct(x):
            signed=0
            for j in range(k):
                width=w+2*j
                signed+=2*(x&((1<<width)-1)).bit_count()-width
                x=x^((x<<1)|(x<<2))
            return signed
        assert caps[k](w)==max(direct(x) for x in range(1,1<<(w+r),2))
print('All 35 short suffix maxima agree with independent enumeration.')
a=np.memmap(sys.argv[1],'<u4','r').reshape(-1,4)
N=len(a)
assert N==2**24
B,C,H,_=a.T
D=2*int(B.sum())-N*N
def extend(b):
    cut=int(C[b])
    phase=[2*int(z)-cut for z in H[b:b+32]]
    assert b%32==0
    def west(t): return phase[t%32]
    # U[h] bounds D(N+h). No condition on the first free suffix
    # other than its width and black right endpoint.
    U={0:D}
    for h in range(1,5000):
        def band(k):
            t=N+h-k
            assert t>=b
            return U[h-k]+sum(west(t+i) for i in range(k))+caps[k](2*t+1-cut)
        U[h]=min(map(band,range(1,min(h,5)+1)))
        if h%2==0 and U[h]>=0: break
    else: raise AssertionError("search range exhausted")
    assert U[h]>=0 and h%2==0
    print('base',b,'fixed cut',cut,'known D',D)
    print('first unexcluded even N',N+h,'last even bounds',
          [(N+j,U[j]) for j in range(h-8,h+1,2)])
    print('largest upper bound at excluded even N',max(U[i] for i in range(0,h,2)))
    # Simpler independent partition. Use all possible five-row groups
    # first, then the one remaining group if needed.
    def simple(j):
        w=2*N+1-cut
        p,r=divmod(j,5)
        assert w>=10
        extra=caps[r](w+10*p) if r else 0
        return D+p*(w+12)+5*p*(p-1)+extra+sum(west(N+i) for i in range(j))
    u=max(simple(j) for j in range(2,h,2))
    print('largest simple bound for the same even offsets',u)
    if b: assert u<0
    return h
assert extend(0)==488
assert extend(N-256)==786
