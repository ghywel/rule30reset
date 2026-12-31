"""All nonempty strips of width at most ten between two fixed black bits."""
from itertools import product
def advance(x):
    y=(1,)+x+(1,)
    return tuple(a^(b|c) for a,b,c in zip(y,y[1:],y[2:]))
for w in range(1,11):
    worst=pair=0
    cycles=set()
    for x in product(range(2),repeat=w):
        a=[]
        while x not in a:
            a.append(x)
            x=advance(x)
        j=a.index(x)
        cycles.add(len(a)-j)
        worst=max(worst,j)
        pair=max(pair,1+max((i for i,v in enumerate(a) if v[:2]!=(0,1)[:w]),default=-1))
    print('width',w,'cycles',sorted(cycles),'worst transient',worst,'first pair by',pair)
