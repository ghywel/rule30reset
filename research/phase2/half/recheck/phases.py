"""Independent certificate of Part II's clock extension and separate 64-tick phases."""
from itertools import product
from math import comb, gcd
from sympy import Matrix, ilcm

W = [''.join(w) for k in range(1,5) for w in product('01',repeat=k)]
free = '0 00 000 010 0000 0010 0100 0110'.split()
basis = [30*i+W.index(w) for i in range(3) for w in (free if i==0 else free[2:])]


def histogram(x):
    n=x.bit_length()
    mask=(1<<n)-1
    def occ(word):
        if len(word)>n:
            return 0
        v=(1<<(n-len(word)+1))-1
        for i,b in enumerate(word[::-1]):
            v &= (x if b=='1' else mask^x)>>i
        return v.bit_count()
    return [occ(w) for w in W]


def rows():
    hs=[]
    x=1
    for t in range(2569):
        assert x.bit_length()==1+2*t
        hs.append(histogram(x))
        x ^= 2*x|4*x
    a=0
    for j in range(1284):
        u,v,w=hs[2*j:2*j+3]
        yield (u+v+w,a)
        a+=u[W.index('0000')]-u[W.index('1001')]


def pairing(js, power):
    mat=Matrix([[comb(j,l) for l in range(power+1)]+hist[j] for j in js])
    null=mat.T.nullspace()
    assert len(null)==1
    v=null[0]
    v=v*ilcm(*[int(z.q) for z in v])
    v=v/gcd(*map(int,v))
    if v[-1]<0:
        v=-v
    assert v.T*mat==Matrix.zeros(1,mat.cols)
    return int(v.dot(Matrix([a[j] for j in js])))


hist,a=zip(*rows())
for degree,last1,last2 in [(2,27,31),(4,29,30)]:
    js=list(range(4,last1+1))
    second=js[:-1]+[last2] if degree==2 else [j+1 for j in js]
    values=[pairing(v,degree) for v in (js,second)]
    print('degree',degree,'pairings with A',values,'gcd',gcd(*values))
    assert gcd(*values)==1

# For each residue separately, the selected columns span all word columns
# over Q by the flow argument in R397. Check this directly as well by
# reconstructing the whole sample from each final nonsingular block.
last=[]
for r in range(4,36):
    data=[]
    for i in range(40):
        j=r+32*i
        data.append([comb(i,k) for k in range(5)] + hist[j] + [a[j]])
    y=Matrix(data)
    x=y[:,list(range(5))+[5+c for c in basis]+[95]]
    g=0
    for i in range(15):
        block=x[i:i+26,:]
        det=int(block.to_DM().det())
        g=gcd(g,det)
        if g==1:
            last.append(i+1)
            break
    assert g==1
    # Solving on any nonsingular block gives the same 96 entries.
    fill=block.inv()*y[i:i+26,:]
    assert x*fill==y and fill[-1,:]==Matrix.eye(96)[-1,:]
print('number of consecutive minors needed per pair phase, r=4..35',last)
print('32 phases, j from 4 to 1283, final tick 2568')
