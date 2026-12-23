"""All-time exclusions from the periodic western strip. Bit 0 is west in step()."""
from hashlib import sha256

def step(y,mask):
    return ((y<<2)^(y|(y<<1)))&mask

def phases(length,start,period):
    mask=(1<<length)-1
    y=1
    for _ in range(start):
        y=step(y,mask)
    at=y
    values=[]
    for _ in range(period):
        # Put the west back at the high bit.
        p=int(format(y,'0%db'%length)[::-1],2)
        assert p.bit_length()==length
        values.append(3*p)
        y=step(y,mask)
    assert at==y
    raw=b''.join(v.to_bytes((length+9)//8,'little') for v in values)
    print('width',length,'period return',start,start+period,'3P digest',sha256(raw).hexdigest())
    return values

def near(v):
    # Minimum distance to an integer power of two or zero.
    v=abs(v)
    if not v:return 0
    p=1<<(v.bit_length()-1)
    return min(v-p,2*p-v)

def small():
    length=64
    patterns=phases(length,91,8)
    least=min(near(min(r,(1<<j)-r)) for z in patterns for j in range(10,66)
              for r in [z%(1<<j)])
    print('small minimum distance',least)
    assert least>4
    # Below the periodic range the early width bound already excludes k>=2t.
    x=1
    wins=[]
    for t in range(1,91):
        x=x^((x<<1)|(x<<2))
        if t<32:continue
        e=(-1)**t
        q=(3*x+e)//4
        for k in range(2*t-56,2*t):
            mod=(1<<k)-(-1)**k
            for r in range(k):
                if (q-e*((-2)**r))%mod==0:
                    assert k==2*t-56
                    wins.append((t,k,(-r)%k))
    print('equality cases from 32 through 90 (tick, gap, index class)',wins)
    assert wins==[(32,8,6)]
    z=21
    for _ in range(32):z=z^((z<<1)|(z<<2))
    assert z%85==0

def large():
    length,start,period=87868,131072,32
    patterns=phases(length,start,period)
    W=32
    size=1<<W
    bad={((a+d)%size) for j in range(W+1) for a in (1<<j,-(1<<j)) for d in range(-2,3)}
    checked=0
    fail=[]
    for phase,z in enumerate(patterns):
        # Test bits j-32 .. j-1 where j=length+1-c, j>=34.
        raw=z.to_bytes((length+9)//8,'little')
        for j in range(34,length+2):
            pos=(j-W)//8
            v=(int.from_bytes(raw[pos:pos+5],'little')>>(j%8))&(size-1)
            checked+=1
            if v in bad:fail.append((phase,length+1-j,v))
    print('large windows',checked,'ambiguous',len(fail),'first',sorted(fail,key=lambda v:v[1])[:5])
    assert checked==period*(length-32) and not fail

if __name__=='__main__':
    small()
    large()
