"""R551. Independent enumeration of the two boundary columns in the S74 tile phase z=0."""
from itertools import product
from collections import Counter

def q(t, j):
    return int("1001111110000011000101101100"[(j + 6*t) % 28])

def edges(w, v, a, t):
    # The state is v = column 1. The freely chosen input is w = wall.
    return ((q(t, 3) ^ (q(t, 2) | v)) == q(t+1, 2)
            and (q(t, 2) ^ (v | w)) == a)

assert all((q(t,j+1) ^ (q(t,j) | q(t,j-1))) == q(t+1,j)
           for t in range(14) for j in range(2,30))
assert all(q(t,7+t) for t in range(28))
paths = [((),(v,)) for v in range(2)]
for t in range(14):
    paths = [(ws+(w,), vs+(a,)) for ws,vs in paths for w,a in product(range(2),repeat=2)
             if edges(w,vs[-1],a,t)]
assert Counter((v[0],v[-1]) for w,v in paths) == {(0,0):864, (0,1):288}
# Every next block starts at 0, so exactly the 0 -> 0 paths extend indefinitely.
loops = {(w,v[:-1]) for w,v in paths if v[-1]==0}
assert len(loops)==864 and len({w for w,v in loops})==864
assert len({v for w,v in loops})==8
print("864 independent boundary blocks per 14 ticks, 8 first-neighbour words")
def sample(changed):
    return tuple(tuple(q(t,j) ^ int(changed and t==j) for t in range(14)) for j in (0,1))
for changed in (False,True):
    pair=sample(changed)
    assert pair in loops
    print("wall, neighbour", *(''.join(map(str,b)) for b in pair))
assert all(sum(q(t,j) for t in range(14))==7 for j in range(28))
assert [sum(b) for b in sample(True)] == [6,6]
