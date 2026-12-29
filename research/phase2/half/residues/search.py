"""Look for compact two-phase counterhistories. Only a positive witness is evidence.
Requires python-sat with CaDiCaL. No timeouts or unsatisfiable instances are used as bounds.
"""
from itertools import product
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195


def zero(f,ids,t,r,js,e):
    # Compact ternary decision diagram. The two totals still to be supplied
    # by a suffix, measured in units of the residue stride.
    from functools import lru_cache
    @lru_cache(None)
    def node(i,c,d):
        if i == len(js):
            return True if (c,d)==(0,0) else False
        k=len(js)-i
        if abs(c)>k or abs(d-i*c)>k*(k-1)//2:
            return False
        children=[node(i+1,c-s,d-s*i) for s in (-1,0,1)]
        if all(v is False for v in children):
            return False
        a=ids.id(('sum',t,r,i,c,d))
        n,p=e(t,js[i],-1),e(t,js[i],1)
        for v,ex in zip(children,[[-n],[n,p],[-p]]):
            if v is not True:
                f.append([-a]+ex+([] if v is False else [v]))
        return a
    f.append([node(0,0,0)])


def search(n, modulus, fixed_edge):
    ids, f = IDPool(), CNF()
    def x(t,j):
        return ids.id(('x',t,j))
    def e(t,j,s):
        return ids.id(('e',t,j,s))
    for t in range(2):
        for j in (-2, -1, 0, 1, 2, 3, n-2, n-1):
            f.append([x(t,j) if (fixed_edge and j==0) or ((j>=0 or not fixed_edge) and j%2==t) else -x(t,j)])
    bad = []
    for t in range(2):
        for j in range(n):
            a,b,c,y = x(t,j),x(t,j-1),x(t,j-2),x(1-t,j)
            bad += [e(t,j,1),e(t,j,-1)]
            # The next two columns past n are legal by the alternating tail.
            for A,B,C,Y in product(range(2),repeat=4):
                exclude = [-v if bit else v for v,bit in zip((a,b,c,y),(A,B,C,Y))]
                diff = Y - (C ^ (B | A))  # western front
                if diff and not B:
                    f.append(exclude)
                else:
                    for s in (1,-1):
                        f.append(exclude + [e(t,j,s) if s == diff else -e(t,j,s)])
            if j:
                f.append([-b,-c,-y,-x(1-t,j-1)])
        for r in range(modulus):
            zero(f,ids,t,r,range(r,n,modulus),e)
    f.append(bad)
    with Cadical195(bootstrap_with=f) as s:
        s.conf_budget(25000)
        if s.solve_limited():
            m = set(s.get_model())
            for t in range(2):
                print(''.join('1' if x(t,j) in m else '0' for j in range(n)))
                print('errors',[(j,d) for j in range(n) for d in (-1,1) if e(t,j,d) in m])
            return True
    return False


if __name__ == '__main__':
    for m,edge,widths in [(1,False,range(12,35,2)), (6,True,range(42,97,6))]:
        for n in widths:
            if search(n,m,edge):
                print('width',n,'modulus',m,'fixed_edge',edge,flush=True)
                break
        else:
            print('No witness returned under these search settings at modulus',m,flush=True)
