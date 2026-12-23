"""Read two choices directly from a seed prefix, before the fork's last pulse.
Reference labels are checked as full solutions with the right western boundary.
No use of the eventual child as input. Clock bit 0 is phase 0.
"""
def bit(w,t):
    return w>>(t%16)&1

def step(x):
    return (x<<2)^(x|(x<<1))

def test(f,b,t):
    w=[0]*(f+1)
    w[f-1]=b
    for i in range(f-2,-1,-1):
        a=w[i+2]
        w[i]=((a>>1)|((a&1)<<15))^(a|w[i+1])
    def phase(i):
        return int(''.join(str(bit(a,i)) for a in reversed(w)),2)
    ref=[phase(i) for i in range(16)]
    mask=(1<<(f+1))-1
    for i in range(16):assert step(ref[i])&mask==ref[(i+1)%16]
    assert w[0]==65535 and w[f-2]==b and w[f]==0
    through=mask>>4
    x=1
    for i in range(t):
        if i==t-1:assert (x^ref[i%16])&through
        x=step(x)&through
    # Even the four nearer positions are absent from x.
    west=x^ref[t%16]
    assert west&through==0
    # Restore one extra cell from a replay of the last step.
    y=1
    for _ in range(t):y=step(y)&(mask>>3)
    assert (y^ref[t%16])&(mask>>3)==1<<(f-3)
    i=t
    while not bit(b,i):i+=1
    first=i
    while bit(b,i):i+=1
    k=i-first
    z=k%2
    wheel=0
    for i in range(t,t+16):
        wheel|=z<<(i%16)
        z^=bit(b,i)
    assert z==k%2
    print('f',f,'checkpoint',t,'phase',t%16,'bit f-3 actual / settled',
          y>>(f-3),bit(w[f-3],t),'B run',first,k,'forecast',hex(wheel))
    # Independent validation on the uncut strip. Simultaneously test every
    # assignment to the four ignored cells and return of the whole prefix.
    full=(mask<<1)|1
    y=1
    s=-1
    for i in range(t+64):
        if i==t:base=y&(mask>>3)
        if y>>f&1:s=i
        y=step(y)&full
    assert y&mask==ref[t%16] and y>>(f+1)==bit(wheel,t)
    for v in range(16):
        u=base|(v<<(f-2))
        for _ in range(64):u=step(u)&full
        assert u==y
    for i in range(t,t+16):
        assert y>>(f+1)==bit(wheel,i)
        y=step(y)&full
    assert y==u
    print('  all 16 completions agree, seed last pulse',s,'forecast lead',s-t)
    return wheel,s

if __name__=='__main__':
    assert test(53207,0x28c3,71109)==(0x3082,71115)
    assert test(58286,0x6f74,77905)==(0xb5a7,77909)
