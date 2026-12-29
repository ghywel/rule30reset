"""Look for compact two-phase counterhistories. Only a positive witness is evidence.
Requires python-sat with CaDiCaL. No timeouts or unsatisfiable instances are used as bounds.
"""
from itertools import combinations, product
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195


def patterns(n, cap):
    # Equal mass and dipole within one class r + 6i.
    yield [0] * n
    for k in range(2, min(n // 2, cap) + 1):
        for support in combinations(range(n), 2*k):
            for plus in combinations(support, k):
                if 2 * sum(plus) == sum(support):
                    yield [1 if i in plus else -1 if i in support else 0 for i in range(n)]


def search(n, isolated, cap):
    ids, f = IDPool(), CNF()
    def x(t,j):
        return ids.id(('x',t,j))
    def e(t,j,s):
        return ids.id(('e',t,j,s))
    for t in range(2):
        for j in (-2, -1, 0, 1, 2, n-2, n-1):
            f.append([x(t,j) if j == 0 or (j > 0 and j % 2 == t) else -x(t,j)])
    bad = []
    for t in range(2):
        for j in range(n):
            a,b,c,y = x(t,j),x(t,j-1),x(t,j-2),x(1-t,j)
            bad += [e(t,j,1),e(t,j,-1)]
            # The next two columns past n are legal by the alternating tail.
            for A,B,C,Y in product(range(2),repeat=4):
                exclude = [-v if bit else v for v,bit in zip((a,b,c,y),(A,B,C,Y))]
                diff = Y - (A ^ (B | C))
                if diff and not B:
                    f.append(exclude)
                else:
                    for s in (1,-1):
                        f.append(exclude + [e(t,j,s) if s == diff else -e(t,j,s)])
            if isolated and j:
                f.append([-b,-c,-y,-x(1-t,j-1)])
        for r in range(6):
            js = range(r,n,6)
            picks = []
            for p in patterns(len(js),cap):
                selector = ids.id(('p',t,r,tuple(p)))
                picks.append(selector)
                for j,s in zip(js,p):
                    if s:
                        f.append([-selector,e(t,j,s)])
                    else:
                        for sign in (-1,1):
                            f.append([-selector,-e(t,j,sign)])
            f.append(picks)
    f.append(bad)
    with Cadical195(bootstrap_with=f) as s:
        s.conf_budget(50000)
        if s.solve_limited():
            m = set(s.get_model())
            for t in range(2):
                print(''.join('1' if x(t,j) in m else '0' for j in range(n)))
                print('errors',[(j,d) for j in range(n) for d in (-1,1) if e(t,j,d) in m])
            return True
    return False


if __name__ == '__main__':
    for isolated,cap in [(True,2),(True,4),(False,3)]:
        for n in range(24,97,2):
            if search(n,isolated,cap):
                print('width',n,'isolated',isolated,'cap',cap)
                raise SystemExit
    print('No witness returned under these search settings.')
