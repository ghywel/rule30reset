"""Compute a short periodic left prefix with a direct singleton recurrence."""
from examples import dry
x=1
w=87866+64
mask=(1<<w)-1
rows=[]
for t in range(262144):
    if t>=262144-128:rows.append(x)
    x=((x<<2)^(x|(x<<1)))&mask
for a,p in [(2,1),(7,2),(28,4),(399,8),(87866,16)]:
    assert (rows[-1]^rows[-1-2*p])&((1<<w)-1)==0 or a<87866
    assert all((rows[t]^rows[t+2*p])&((1<<(a+33))-1)==0 for t in range(128-2*p)) if a>=28 else True
    assert all((rows[t]>>a)&1==0 and (rows[t]^rows[t+p])&((1<<(a+2))-1)==(1<<(a+1)) for t in range(128-p))
    words=[format((x>>a)&((1<<33)-1),'033b')[::-1] for x in rows[-2*p:]]
    for width in (6,7,8,9,16,23,32):
        misses=[t for t in range(p) if all(dry(words[t+q][:width+1]) for q in [0,p])]
        if misses:print('origin',a,'old clock',p,'width',width,'paired misses',misses,'example',*(words[misses[0]+q][:width+1] for q in (0,p)))
