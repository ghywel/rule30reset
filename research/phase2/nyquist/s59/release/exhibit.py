from itertools import accumulate
import numpy as np

end = 6000
origin = end + 2
width = 2 * origin + 2
truth = np.array([(30 >> neighborhood) & 1 for neighborhood in range(8)], dtype=np.uint8)
image = np.zeros((end + 1, width), dtype=np.uint8)
image[0, origin] = 1
for row, new_row in zip(image[:-1], image[1:]):
    new_row[1:-1] = truth[4*row[:-2] + 2*row[1:-1] + row[2:]]


def bit(time, site):
    return int(image[time, origin+site])


def wheel(index, time):
    return bit(time, index-time)


def spin(time, site):
    return 2*bit(time, site)-1


def ray(time, site, cut):
    charge = 0
    for i in range(max(0, (time+site-cut)//2)):
        tick = time-1-i
        cell = site-i
        assert tick >= 0
        if not (bit(tick, cell) or bit(tick, cell+1)):
            charge += (-1)**i * spin(tick, cell-1)
    return charge


def rest(time, site, cut):
    return spin(time, site) - 2*ray(time, site, cut)


def also_rest(time, site, cut):
    steps = max(0,(time+site-cut)//2)
    return (-1)**steps * spin(time-steps, site-steps)


for cut in (2,7,10,28):
    print('cut',cut,'rests at 200..207',[rest(t,0,cut) for t in range(200,208)])

assert all(wheel(j,t)==wheel(j,t+16) for j in range(402) for t in range(1500,end+1-16))
alternating = [sum((-1)**t*(2*wheel(j,t)-1) for t in range(1500,1516)) for j in range(402)]
for j in range(401):
    start = 3000+j
    assert sum(rest(t,0,j) for t in range(start,start+32)) == (-1)**j*(alternating[j]-alternating[j+1])
print('nonzero cut drifts',sum(a!=b for a,b in zip(alternating[:-1],alternating[1:])),'of 401')


def spread(values):
    x = list(accumulate(values, initial=0))
    return max(x)-min(x)


for j,s,p in ((7,2,2),(28,31,4),(399,501,8)):
    hits = [t for t in range(end+1-p) if wheel(j,t) or wheel(j+1,t)==wheel(j+1,t+p)]
    onset = max(hits,default=-1)+1
    assert onset==s
    print('doubling',j,p,'onset',onset)
    largest, from_zero = [], []
    for cut in range(j,j+3):
        by_site = []
        for site in (0,-37,-5,1,2,40,133):
            start = 2*(onset+p+3)+j+abs(site)
            # For later times the rest is one terminal spin. Check this against
            # direct ray sums over two complete periods and use the direct spin
            # lookup for the long-window spread.
            assert all(rest(t,site,cut)==also_rest(t,site,cut) for t in range(start,start+4*p))
            by_site.append(spread(also_rest(t,site,cut) for t in range(start,3000)))
        largest.append(by_site)
        from_zero.append(max(map(abs,accumulate((rest(t,0,cut) for t in range(400)),initial=0))))
    print('later maxima',largest,'prefix maxima',from_zero,'prefix bound',2*onset+3*p+j+7)

print('strip',spread(ray(t,0,7)-ray(t,0,28) for t in range(110,400)))
disagree = [t for t in range(200,261) if bit(t,0)!=bit(t+8,0)]
assert disagree == [t for t in range(200,261) if ray(t,0,10)!=ray(t+8,0,10)]
print('cut 10 failures',len(disagree))
