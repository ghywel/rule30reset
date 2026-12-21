"""All six possible exits after an identical arbitrarily long active streak.

W is site 0. Initial row y is at tick 0 after a known interruption.
An independently constructed finite predecessor verifies its start.
For n ≥ 1 all six rows give WCE = 011, 010, 111, 100, ... with a W
interruption into date 0. The first four choices give an extra common
row 000. The printed length counts rows from date 0 inclusive.
"""
from itertools import product


def launch(n, delay, toggle_west, toggle_east):
    d, u = 15*n+1, 5*n+1
    r = d+8
    y = {i: int(i%5 == 1) for i in range(-r,r+1)}
    y[-d-1-delay] ^= 1
    y[-d-2-delay] ^= toggle_west
    y[3+u] ^= toggle_east
    return y


def prior(y):
    r = max(y)
    a = {r+1:0,r:0}
    for i in reversed(range(min(y),r+1)):
        a[i-1] = y[i] ^ (a[i] | a[i+1])
    return a


def tick(a):
    return {i: (30 >> (4*a[i-1]+2*a[i]+a[i+1]))&1
            for i in range(min(a)+1,max(a))}


def sites(a):
    return ''.join(str(a[i]) for i in range(3))


def interrupt(a,b):
    return ''.join(c for i,c in enumerate('WCE') if a[i] == b[i] == 0)


def trial(n):
    common, longer = set(), set()
    endings = []
    for delay, w, e in [(0,i,j) for i,j in product(range(2),repeat=2)] + [(2,0,0),(2,0,1)]:
        a = launch(n,delay,w,e)
        pre = prior(a)
        assert tick(pre) == a and sites(pre) == '011'
        assert sites(a) == '010' and interrupt(pre,a) == 'W'
        rows = [sites(pre),sites(a)]
        for t in range(1,15*n+5):
            z = tick(a)
            ended = interrupt(a,z)
            if ended:
                break
            rows.append(sites(z))
            a = z
        assert t == 15*n+3+int(ended=='W')
        common.add(tuple(rows[:15*n+3]))
        if not delay:
            longer.add(tuple(rows))
        endings.append(ended)
    assert len(common)==len(longer)==1
    assert next(iter(common))[-1] == '111'
    assert next(iter(longer))[-1] == '000'
    assert set(endings)=={'C','CE','WC','WCE','W','E'}
    return 15*n+2, endings


if __name__ == '__main__':
    for n in [1,2,3,5,8,13,21,34]:
        t, exits = trial(n)
        print(n,t,*exits)
