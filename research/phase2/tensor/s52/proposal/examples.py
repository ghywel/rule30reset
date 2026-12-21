"""Independent checks for the two numerical cells of the S52 essay."""
from itertools import product


def tick(left, east):
    """Use the rule number directly. Drop the unresolved right endpoint."""
    return [(30 >> (4*l+2*c+r)) & 1 for l,c,r in zip([left]+east,east,east[1:])]


def steps(x, n):
    y = [(x >> i) & 1 for i in range(n+8)]
    for _ in range(n):
        y = tick(1, y)
    return y


def check():
    initial = [sum(2**(2*i+1) for i in range(12)), 19]
    rows = [steps(x, 7) for x in initial]
    print('First free reading, first eastern children on the two rows')
    for v in (0,1):
        children = [tick(v, y)[0] for y in rows]
        assert children == [1-v, v]
        print(v, children)
    assert all(tick(a, rows[0])[0] != tick(a, rows[1])[0]
               for a,b,c in product((0,1), repeat=3))
    x = 0xabe25190bc5
    times = []
    prefix = 8
    print('Odd and even radius, one tick early, on time, H, K')
    for k in range(1,5):
        pattern = [0,1]*k
        h = next(n for n in range(9*k+1) if steps(x, n)[:2*k]==pattern)
        assert h==9*k
        times.append(h)
        if k>1:
            prefix = max(prefix, h-2*k+2)
        assert prefix==[8,16,23,30][k-1]
        fmt = lambda t: ''.join(map(str,steps(x,t)[:2*k]))
        print(2*k-1,2*k,fmt(h-1),fmt(h),h,prefix)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    check()
