"""Finite m=22 witnesses with the real first western fork and a direct replay.
No imports or external data. In the row representation bit d is d steps east
of the western tip. In temporal words bit t is tick t.
"""
F = 53_207
N = 720
WEST = (1 << (F+1)) - 1
MASK = (1 << (F+2)) - 1
def step(x):
    return ((x<<2)^((x<<1)|x)) & MASK

# Establish the clock independently, proving periodicity by a full prefix return.
x = 1
for _ in range(72_000):
    x = step(x)
ref = []
for t in range(16):
    ref.append(x)
    x = step(x)
assert x == ref[0]
def label(j):
    return sum(((r>>j)&1)<<t for t,r in enumerate(ref))
assert (label(F-1),label(F),label(F+1)) == (0x28c3,0,0x3082)

def construct(parity, member, pulse=False):
    cycle = ['0010011110','1111000100'][member]
    tail = [['0010011110010100100','1111000100101010011'],
            ['001001111000100101010011','111100010011110010100100']][parity][member]
    # At time T match the real strip at the chosen phase beginning with 01.
    # For a shared last black pulse, trim the initial two discrepancies,
    # then prepend a black fork and a common zero at its west neighbour.
    s = ('0' + (cycle*N)[2:] if pulse else cycle*N) + tail
    T = len(s)
    phase = 5+5*parity
    start = (phase-T)%16
    mask = (1<<T)-1
    chunk = ((1<<(T+16-T%16))-1)//65535
    def periodic(v):
        return ((((v>>start)|(v<<(16-start)))&65535)*chunk)&mask
    # a,b are the first T bits of two traces. u,v are their subsequent
    # periodic wheels in the reference clock, starting from phase at T.
    a,b = int(pulse), int(s[::-1],2)
    u,v = 0,0x28c3
    assert (v>>phase)&3==2
    bits = [str(a&1)]
    matched = 0
    for j in range(1,F):
        bits.append(str(b&1))
        matched = matched+1 if b==periodic(v) else 0
        if matched==2: break
        a,b = b,((a>>1)|(((u>>phase)&1)<<(T-1)))^(a|b)
        u,v = v,(u>>1|((u&1)<<15))^(u|v)
    assert matched==2
    # At two exact traces the inversion agrees with the entire remaining west.
    x = (ref[start]&((1<<(F-j))-1)) | (int(''.join(bits),2)<<(F-j)) | (1<<(F+1))
    founder = x
    assert x&1 and x.bit_length()==F+2
    for t,q in enumerate(s):
        assert (x>>F)&1 == int(pulse and t==0)
        assert (x>>(F-1))&1 == int(q)
        x = step(x)
    assert (x^ref[phase])&WEST == 0  # proves forever white and healed
    z = 0
    y = x
    for t in range(16):
        z |= ((x>>(F+1))&1) << ((phase+t)%16)
        x = step(x)
    assert x==y and z in [0x3082,0xcf7d]
    print('pulse',int(pulse),'parity',parity,'member',member,'start phase',start,
          'T',T,'join depth',j-1,'wheel',hex(z))
    return founder,z

def distance(a,b):
    # Count shared cells immediately west of f.
    return F-((a^b)&WEST).bit_length()
if __name__=='__main__':
    for pulse in [False,True]:
        samples={}
        for p in range(2):
            a,z=construct(p,0,pulse)
            b,w=construct(p,1,pulse)
            samples[p]=a,b
            varying = [j for j in range(1,23) if ((a^b)>>(F-j))&1]
            print('  varying distances',varying,'black counts',a.bit_count(),b.bit_count())
            assert (z!=w)==bool(p)
            assert ((a^b)>>F)==0
            if pulse:
                assert all((v>>(F-1))&7==6 for v in (a,b))
                assert all(step(v)>>(F+1)==1 for v in (a,b))
            assert ((a^b)&((1<<(F-22))-1))==0
            if pulse:
                assert a.bit_count()==b.bit_count()
                assert varying == [5,7,10,13,18,22]
        matches = [distance(a,b) for a,b in zip(samples[0],samples[1])]
        print('near-fork agreements across parities',matches)
        assert min(matches)==14422-2*int(pulse)
        if pulse:
            assert all(a>>F==b>>F for a,b in zip(samples[0],samples[1]))
            # Equalise populations across both experiments with distant
            # padding. Preserve a 14,420-cell neighbourhood on both sides.
            padded=[]
            for p in range(2):
                ext=((1<<271) if p==0 else (1<<272)-1) << (F+14422)
                padded += [x | ext for x in samples[p]]
            assert len({x.bit_length() for x in padded})==1
            assert {x.bit_count() for x in padded}=={23190}
            print('All four padded founders have width',padded[0].bit_length(),'and weight 23190')
