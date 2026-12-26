"""Exact finite-width calculations and direct orbit test for the block controller."""
from fractions import Fraction as F
from pathlib import Path
import re


def moments():
    data = (Path(__file__).resolve().parents[2] / 'population/displacements/nullray19.txt').read_text()
    lag = [F(1)] + [F(int(n), 2**int(k)) for n,k in re.findall(r'c=(-?\d+)/2\^(\d+)',data)]
    assert len(lag)==20
    print('width, D, spin threshold in centre, absolute density shift')
    for w in range(1,21):
        c = w//2
        A = [[lag[abs(i-j)] for j in range(w)] + [F(i==c)] for i in range(w)]
        for i in range(w):
            pivot = A[i][i]
            assert pivot>0
            A[i] = [x/pivot for x in A[i]]
            for j in range(w):
                if j!=i:
                    A[j] = [x-A[j][i]*y for x,y in zip(A[j], A[i])]
        b = [row[-1] for row in A]
        assert all(sum(lag[abs(i-j)]*b[j] for j in range(w)) == int(i==c) for i in range(w))
        D = 2*w-1
        q = 1/(D*sum(map(abs,b)))
        print(w,D,round(float(q),9),round(float(q)/2,9))
        if w in (5,9,13,19):
            print('  exact spin',q)
        if w==9:
            assert q>F(1,100)
            assert check_matrix(w)==lag[:w]


def signs(y,w):
    # y starts with a black bit at the ray source. Move with the ray.
    out = []
    for _ in range(w):
        out.append(2*(y&1)-1)
        y ^= (y>>1)|(y>>2)
    return out


def check_matrix(w):
    h = [signs(1+2*j,w) for j in range(1<<(2*w-2))]
    rows = [[sum(x[i]*x[j] for x in h) for i in range(w)] for j in range(w)]
    assert all(rows[i][j]==rows[0][abs(i-j)] for i in range(w) for j in range(w))
    return [F(x,len(h)) for x in rows[0]]


def best_block(y,err):
    # Minimise the dot product with the old error. The final observation
    # only needs coordinates through 2(w-1). Earlier rows need one extra
    # site per step. Each sign is tried, regardless of greedy performance.
    w=len(err)
    D=2*w-1
    y &= (1<<(D+2*w))-1
    def search(x,k):
        if k==0:
            return 0, []
        z=2*(x^((x>>1)|(x>>2)))
        dot=sum(u*v for u,v in zip(err,signs(z|1,w)))
        return min((score+(2*b-1)*dot,[b]+suffix) for b in (0,1)
                   for score,suffix in [search(z|b,k-1)])
    return search(y,D)


def demo():
    """Each new western bit is chosen from the actually observed eastern state.
    Try a quick greedy sign and fall back to a full block search if needed.
    All scores and comparisons are integer. Time zero has x>=0 fixed to 1000...
    """
    a,w,blocks,num,den=-4,9,1024,1,100
    D = 2*w-1
    assert a<0<a+w
    size = blocks*D
    # Choose the western boundary at x=a directly from tick one.
    # y is the half-row at x>=a. z below is its input from the next tick.
    y = 1<<(-a)
    target = [num if i==-a else 0 for i in range(w)]
    err = [0]*w
    bits = []
    spike = 0
    # Try greedy, accepting only if the final residual has Euclidean norm <= 20.
    # Force the first block down the fallback path to exercise both branches.
    fallback=0
    for block in range(blocks):
        start, old = y, err
        for attempt in (0,1):
            if attempt:
                y,err=start,old
                predicted,choices=best_block(y,err)
                fallback+=1
            trial=[]
            for i in range(D):
                z=2*(y^((y>>1)|(y>>2)))
                h=signs(z|1,w)
                b=choices[i] if attempt else int(sum(u*v for u,v in zip(h,err))<=0)
                y=z|b
                trial.append(b)
                err=[e+(2*b-1)*den*u-v for e,u,v in zip(err,h,target)]
            if attempt:
                assert predicted*den==sum(e*(f-e+D*v) for e,f,v in zip(old,err,target))
                break
            if block and sum(e*e for e in err)<=(20*den)**2:
                break
        bits.extend(trial)
        spike=max(spike,max(map(abs,err)))
    # Recover the initial west by prescribing x=a in a literal physical-row evolution.
    # Each new western input is the necessary cell at (t-1,a-1). Invert columns to its west.
    first=1<<(-a)
    west = first
    p = sum(b<<i for i,b in enumerate([0]+bits)) # a<0
    q = 0
    x = first
    for t,b in enumerate(bits):
        q |= ((x>>1)&1)<<t
        x = (((x<<1)^(x|(x>>1)))&~1)|b
    for j in range(size):
        p,q = (p>>1)^(p|q),p
        west = (west<<1)|(p&1)
    # Bits west of the reconstructed segment do not reach these observations.
    x = west
    sums=[0]*w
    regular=[0]*w
    worst=[0]*w
    assert x>>(size-a)==1
    for t in range(size+w):
        for i in range(w):
            s=2*((x>>(t+size+i))&1)-1
            if 1<=t-i<=size:
                sums[i]+=s
            if t<size:
                regular[i]+=s
                worst[i]=max(worst[i],abs(regular[i]*den-target[i]*(t+1)))
        x=(x<<2)^(x|(x<<1))
    assert [s*den-v*size for s,v in zip(sums,target)]==err
    print('ticks',size,'fallback blocks',fallback,'max block-end coordinate error',spike/den)
    print('vertical signed leads',regular,'prefix residuals',[e/den for e in worst])


if __name__=='__main__':
    moments()
    demo()
