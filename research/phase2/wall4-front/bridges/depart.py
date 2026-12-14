"""Can a departure from the five-tick ring preserve the next white?"""
from collections import Counter

ring=['00111111','01110000','01100100','01101111','00100100']


def kick(y,z,mask):
    return ((y<<2)^((y<<1)|y)^(z<<1)) & mask


def possible(k,phase,length=48,cap=2048):
    """k repeated blocks. Initially force the opposite first child, then allow both."""
    half=4*k
    mask=(1<<(2*half+1))-1
    start=int((ring[phase]*k)[::-1],2)
    source=int(ring[phase][1])^int(ring[(phase+1)%5][1])
    assert kick(start,source,mask)==int((ring[(phase+1)%5]*k)[::-1],2)
    # At time r since departure, the last determined row is at r+half,
    # at and beyond wheel 2*half. No input from r+1 on can reach that wheel.
    def ok(y):
        for _ in range(half):
            y=kick(y,0,mask)
        return not y>>(2*half)
    layer={start^2}
    for elapsed in range(length+1):
        layer={y for y in layer if ok(y)}
        if not layer:
            return elapsed
        if len(layer)>cap:
            return 'cap'
        layer={kick(y,z,mask) for z in range(2) for y in layer}
    return 'open'


if __name__=='__main__':
    kinds=Counter()
    for k in range(1,65):
        stages=tuple(possible(k,c) for c in range(5))
        kinds[sum(type(t)!=int for t in stages)]+=1
        print(8*k,*stages,flush=True)
    print(kinds)
