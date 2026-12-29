"""Closed west-first edits. Test their signatures, then synthesize arbitrary
integer residue moments by sparse concatenation. No SAT solver needed.
All block lengths are multiples of an even m. Unit of displacement = m.
"""
from dataclasses import dataclass
from math import comb,lcm
from pathlib import Path


def true(x):
    # Rule30ZeroBoundary.IntegerForm.F. The low bit is next to the white wall.
    return (x>>1) ^ (x | (x<<1))


def inspect(p, wall):
    """Scan a complete word of pair letters against local Rule 30."""
    assert len(p)%2==0 and p[-2:]==[1,2]
    u,v=(0,0) if wall else (1,2)
    ds=[]
    for j,w in enumerate(p):
        for i in (0,1):
            a,b,c,y,prev=[(s>>h)&1 for s,h in ((u,i),(v,i),(w,i),(w,1-i),(v,1-i))]
            d=y-(a^(b|c))
            assert not (prev and a and b and y), ('survivors',j)
            if d:
                assert b, ('white',j)
                ds.append((j,i,d))
        u,v=v,w
    return ds


def alt(j):
    return 1+j%2


def clipped(p,n):
    # n is the clock. Start with an odd row of length len(p)+1.
    w=len(p)+1+n
    return int(''.join(str(((p[j] if j<len(p) else alt(j))>>(n%2))&1) for j in range(w)),2)


def wall_check(p,m,d,steps,dipole=True):
    assert p[0]==3
    ds=inspect(p,True)
    for n in range(steps):
        x,y=clipped(p,n),clipped(p,n+1)
        f=true(x)
        assert x&y&1 and y.bit_length()==x.bit_length()+1
        assert y!=f and not ((y^f)&~x)
        assert not (x&y&((x&y)<<1))
        err={i: ((y>>i)&1)-((f>>i)&1) for i in range(y.bit_length()) if ((y^f)>>i)&1}
        assert err=={x.bit_length()-j:s for j,t,s in ds if t==n%2}
        if dipole:
            assert sum(i*v for i,v in err.items())==0
        for k in range(d+1):
            for r in range(m):
                assert sum(v*i**k for i,v in err.items() if i%m==r)==0
    return ds


def raw(m,r,kind):
    # S is the previous letter. A pulse begins by repeating it.
    j=4+(r-4)%m
    s=alt(j-1)
    if kind in (0,1):  # two no-hole pulses with swapped orientation between
        g=6+(kind-6)%m
        word=[s,3]+[s if i%2==0 else 3-s for i in range(g-2)]
        w=word[-1]
        word.extend([w,3,w,3-w])
    elif kind==2:  # one hole
        word=[s,3,0,s,3,s,3-s]
    else:  # two holes. The missing type at j+5 is kind-2.
        word=[s,3,0,5-kind,3,0,3-s,3,3-s,s]
    n=j+len(word)
    p=[alt(i) for i in range(n+4+(-n-4)%m)]
    p[j:n]=word
    assert p[n-2:n]==[alt(n-2),alt(n-1)]
    return p


@dataclass
class Block:
    n:int   # length in multiples of m
    edits:int
    moments:list  # [order][phase*m+residue]
    bits:list|None  # keep only small words


class Builder:
    def __init__(self,m,D):
        self.m,self.D=m,D
        self.unit={}
        self.base={(j,k):self.read(raw(m,j,k)) for j in range(m) for k in range(5)}

    def read(self,p,edge=False):
        m=self.m
        assert len(p)%m==0
        a=[[0]*(2*m) for _ in range(self.D+1)]
        ds=inspect(p,edge)
        for j,i,s in ds:
            for k,v in enumerate(a):
                v[m*i+j%m]+=s*comb(j//m,k)
        return Block(len(p)//m,len(ds),a,p)

    def cat(self,parts):
        m=self.m
        a=[[0]*(2*m) for _ in range(self.D+1)]
        n=edits=0
        bits=[]
        for b in parts:
            if isinstance(b,int):  # blank alternating delay
                if bits is not None:
                    bits=bits+[1,2]*(m*b//2) if m*(n+b)<=100000 else None
                n+=b
                continue
            if bits is not None:
                bits=bits+b.bits if b.bits is not None and m*(n+b.n)<=100000 else None
            for k,row in enumerate(a):
                for h in range(k+1):
                    f=comb(n,k-h)
                    for i,t in enumerate(b.moments[h]):
                        row[i]+=f*t
            n+=b.n
            edits+=b.edits
        return Block(n,edits,a,bits)

    def zero_order(self,t):
        m=self.m
        co={u:0 for u in self.base}
        rem=list(t)
        def add(j,k,a):
            u=j%m,k
            co[u]+=a
            for i,x in enumerate(self.base[u].moments[0]):
                rem[i]-=a*x
        def delta(j,a):
            add(j,1,a)
            add(j,0,-a)
        # Remove the spatial total. The two-hole pulse has mass -1.
        add(0,3,-sum(rem))
        for j in range(m-1,0,-1):
            # Lift e_j - e_(j-1) after adding the two phases.
            a=rem[j]+rem[j+m]
            delta(j-2,a)
            delta(j-1,-a)
            delta(j+1,a)
            add(j-1,2,-a)
            add(j-2,2,a)
        assert all(rem[j]==-rem[j+m] for j in range(m))
        for j in range(m):
            a=rem[j]
            add(j-5,4,a)
            add(j-5,3,-a)
        assert not any(rem)
        # This positive relation makes all coefficients nonnegative.
        n=max(0,max(-v for v in co.values()))
        for j,k in co:
            add(j,k,n*(1 if k<3 else 2))
        assert not any(rem) and min(co.values())>=0
        return self.cat(b for u,b in self.base.items() for _ in range(co[u]))

    def synth(self,k,t):
        m=self.m
        if k==0:
            b=self.zero_order(t)
        else:
            def pair(i,s):
                key=k-1,i,s
                if key not in self.unit:
                    v=[s*int(i==j) for j in range(2*m)]
                    self.unit[key]=self.synth(k-1,v)
                return self.unit[key]
            def layout(delay):
                for i,val in enumerate(delay):
                    p,q=pair(i,1),pair(i,-1)
                    yield from [p,max(0,-val),q,q,max(0,val),p]
            c=self.cat(layout([0]*(2*m)))
            b=self.cat(layout([v-x for v,x in zip(t,c.moments[k])]))
        assert all(not any(row) for row in b.moments[:k]) and b.moments[k]==t
        return b

    def wall(self):
        m=self.m
        b=self.read([3,2]+[1,2]*(lcm(6,m)//2-1),True)
        for k in range(self.D+1):
            b=self.cat([b,self.synth(k,[-v for v in b.moments[k]])])
        assert not any(map(any,b.moments))
        if b.bits is not None:
            assert self.read(b.bits,True).moments==b.moments
            wall_check(b.bits,m,self.D,6,self.D>=1)
        return b


if __name__=='__main__':
    for line in Path(__file__).with_name('blocks.txt').read_text().splitlines():
        if line.startswith('WEST WALL'):
            _,_,m,c,_,p=line.split()
            v=list(map(int,p))
            ds=wall_check(v,int(m),int(m==c),128)
            print('wall',len(v)+1,'mod',m,'dipole mod',c,'128 steps direct F,',len(ds),'errors in two ticks')
            if m=='6':
                for i in (0,1):
                    print('phase',i,' '.join(('+' if s>0 else '-')+str(j) for j,t,s in ds if t==i))
                print('start from wall, low bit first',bin(clipped(v,0))[2:][::-1])
    for m,D in [(2,0),(6,0),(2,1),(6,1),(6,2),(10,3),(12,4)]:
        a=Builder(m,D)
        b=a.wall()
        print('mod',m,'order',D,'width',m*b.n+1,'errors / two ticks',b.edits,
              'direct F' if b.bits is not None else 'block algebra')
