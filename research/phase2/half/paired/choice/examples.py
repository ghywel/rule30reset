"""Direct scalar drives of every rotation of 03ff, 1775, 1abb."""
from collections import Counter
def rotate(x,i):
    i%=16
    return ((x<<i)|(x>>(16-i)))&65535

def drive(c,f):
    row=2*(c&1)
    m=(1<<(f+2))-1
    hist=[]
    for t in range(16*(f//10+10)):
        hist.append(row)
        row=(((row<<2)^(row|(row<<1)))&m&~3)|2*((c>>((t+1)%16))&1)
    assert row==hist[-16]
    s=max(i for i,h in enumerate(hist) if h>>f&1)
    def defects(t):
        return (hist[t]^hist[-16+t%16])&((1<<(f+1))-1)
    def westmask(t):
        x=defects(t)
        return tuple(f-j for j in range(f,-1,-1) if x>>j&1)
    def pair(t):
        return tuple(format((r>>(f-5))&31,'05b') for r in (hist[t],hist[-16+t%16]))
    def word(j):
        return sum((h>>j&1)<<i for i,h in enumerate(hist[-16:]))
    assert word(f)==0 and word(f-1)==word(f-2)
    for j in range(1,f): assert word(j)
    z=word(f+1)
    delta=defects(s)>>(f-1)&1
    pulse=tuple(t-s for t in range(s+1,len(hist)) if defects(t)>>(f-1)&1)
    assert (z>>(s%16)&1)==(1^delta^(len(pulse)%2))
    return s,z,delta,pulse,westmask(s),westmask(s+1),westmask(s+2),pair(s+1)

for c,f in [(0x3ff,4573),(0x1775,646),(0x1abb,2029)]:
    results=Counter()
    for i in range(16):
        s,z,d,after,w0,w1,w2,pair=drive(rotate(c,i),f)
        if c==0x3ff:
            assert rotate(z,-i)==0xf7b0
            assert w2==()
            if i<13:
                assert (w0,w1,pair,after)==((0,2,5),(1,2,3,4,5),('11110','00001'),(1,))
            else:
                assert (w0,w1,after)==((0,1),(),())
        results[(hex(rotate(z,-i)),z.bit_count(),(s-i)%16,d,after)]+=1
    print(hex(c),results)
