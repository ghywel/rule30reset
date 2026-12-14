"""Packed t-tick Rule 30 lookup for a single cell or a contiguous row.
Coordinates increase eastward. Bit zero is the westernmost input.
"""
from functools import cache


def _apex(x,t):
    for _ in range(t):
        x ^= (x>>1)|(x>>2)
    return x&1


@cache
def packed(t=8):
    """Two bits per interior prefix. Cost grows as 4**t."""
    if t<1:
        raise ValueError("The jump must be positive")
    size=1<<(2*t-2)
    data=bytearray((size+3)//4)
    for key in range(size):
        base=_apex(key<<1,t)
        gate=base^_apex((key<<1)|(1<<(2*t-1)),t)
        data[key>>2]|=(base|(gate<<1))<<(2*(key&3))
    return bytes(data)


def predict(cone,t=8):
    """Return the exact output. Inspect the last two bits only on a live gate."""
    data=packed(t)
    key=(cone>>1)&((1<<(2*t-2))-1)
    entry=(data[key>>2]>>(2*(key&3)))&3
    bit=(cone^entry)&1
    if entry&2:
        bit ^= int(bool((cone>>(2*t-1))&3))
    return bit


def jump(bits,t=8):
    """On sites [0,n) return the interior at [t,n-t), with no exterior assumed."""
    if any(b not in '01' for b in bits):
        raise ValueError("Use a binary string from west to east")
    packed(t)
    width=2*t+1
    window=0
    out=[]
    for j,b in enumerate(bits):
        window=(window>>1)|(int(b)<<(width-1))
        if j+1>=width:
            out.append(str(predict(window,t)))
    return ''.join(out)


if __name__=='__main__':
    for t in range(1,9):
        for x in range(1<<(2*t+1)):
            assert predict(x,t)==_apex(x,t)
    assert len(packed(8))==4096
    # The rejected forecast at age 64. Nineteen ancestors give three cells.
    assert jump("1111000111101000111")=="111"
    print("All cones through eight ticks passed. Eight-tick lookup uses 4096 bytes.")
