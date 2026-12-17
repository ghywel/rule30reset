"""Read through the next black run. Python 3.10+. See README for the bounds."""
from forecast import (mask, neg, first, second, distance, break_west,
                      break_east, reverse, split, gap, seed)

# Digits are in physical order from site +1 eastwards.
PERIOD = ('0','1','001','101','000101','110101')
RATIONAL = ((0,1),(-1,3),(-1,9),(-5,9),(5,63),(-11,63))
LOSS = (0,1,0,5,3,6)


def match(e_number, width, r):
    """L before first difference. Finite input with white continuation."""
    num, den = RATIONAL[r]
    n = width + 6
    x = ((e_number * (-1)**width) << 6) + ((2 << n)//3)
    target = ((3*num+2*den) << n)//(3*den)
    assert 0 <= x < 1 << n and x != target
    return n-(x ^ target).bit_length()


def aperture(r, L=0):
    """Inclusive input window, then lower and upper bounds for D at next white."""
    if r <= 5:
        lower, upper = max(1,L-r+1), L+1+sum(LOSS[:r+1])
    else:
        assert 6 <= r < 9
        lower, upper = 1, 18
    return max(1,lower-r), upper+r, lower, upper


def read_window(r, L, word):
    """Bit zero is the first site of the input window."""
    lo, hi, lower, upper = aperture(r,L)
    for i in range(r):
        word = (((word << 1) | 1) ^ (word | (word >> 1))) & mask(hi-lo-i)
    hits = (word >> (lower-lo)) & mask(upper-lower+1)
    assert hits
    return lower + (hits & -hits).bit_length()-1


def next_distance(r, e, width):
    """East in ordinary packed order, bit width-1 at site +1."""
    if r >= 9:
        return 2
    L = match(neg(e),width,r) if r <= 5 else 0
    lo, hi, _, _ = aperture(r,L)
    word = e >> (width-hi) if width >= hi else e << (hi-width)
    return read_window(r,L,reverse(word & mask(hi-lo+1),hi-lo+1))


def after_white(e, width, D, r, s):
    """D at the NEXT white start, after r white then s black ticks."""
    if s >= 9:
        return 2
    if D == r+2:
        return 2
    if D is not None and r-D+1 >= 15:
        return (0,3,1,5,1)[s] if s<=4 else 2
    # An unknown continuation is padded with zeros only to measure prefix agreement.
    # Accept a result only when the full required window has been read.
    h = 8
    while True:
        z = reverse(break_east(e,width,0,r,D,h), h)
        L = match(neg(z),h,s) if s<=5 else 0
        _, hi, _, _ = aperture(s,L)
        if hi <= h:
            return next_distance(s,z,h)
        h = max(h*2,hi)


def forecast_runs(w, e, width):
    """Pin black -> three runs. Pin white -> four. All white -> no changes."""
    D = distance(neg(e),width)
    r = first(neg(w),w & 1,D)
    if r is None:
        return ()
    if w & 1:
        lengths = (r,)
        d2 = next_distance(r,e,width)
    else:
        s = second(w,r,D)
        lengths = r,s
        d2 = after_white(e,width,D,r,s)
    # Repeat at the next white pin, reading more western digits only as needed.
    h = 8
    while True:
        w2 = break_west(w,r,D,h+sum(lengths[1:]))
        if len(lengths)==2:
            w2 = break_west(w2,lengths[1],None,h)
        a = first(neg(w2),0,d2)
        if a is not None and a < h:
            w3 = break_west(w2,a,d2,h-a)
            b = first(neg(w3),1,None)
            if a+b <= h:
                return lengths+(a,b)
        h *= 2


if __name__ == '__main__':
    from argparse import ArgumentParser
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('age',type=int)
    args = ap.parse_args()
    if args.age < 0:
        ap.error('expected a nonnegative age')
    t = args.age
    w,e = seed(t)
    g = gap(w)
    p = split(w,e,t,g)
    print('Age',t,' 16-step gap',g,' pin',p.pin,' first black east',distance(p.east,t))
    if t <= 200:
        print('Signed numbers for returned west, gap, pin, east:',p.wheel,p.gap,p.pin,p.east)
    lengths = forecast_runs(w,e,t)
    time = t
    for i,n in enumerate(lengths):
        print('Ticks',time,'through',time+n-1, 'black' if p.pin^(i%2) else 'white')
        time += n
    print('Tick',time,'switches to white')
