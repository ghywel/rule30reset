"""Exact cost bounds for reading old centre bits from a current eastern word."""
from fractions import Fraction as Q
import sys

def classes(k):
    # Bit 0 is the westernmost cell in each register.
    def output(x):
        for _ in range(k):
            x = x ^ ((x >> 1) | (x >> 2))
        return x & 1
    size = 1 << (2*k)
    toggles = [output(2*r) for r in range(size)]
    transition = [[(2*r+int(a != b)) % size for b in (0, 1)]
                  for r,a in enumerate(toggles)]
    colours = toggles
    while True:
        ids = {}
        refined = []
        for r, (u,v) in enumerate(transition):
            key = colours[r], colours[u], colours[v]
            refined.append(ids.setdefault(key,len(ids)))
        if len(set(refined)) == len(set(colours)):
            break
        colours = refined
    return {colours[r]:(colours[u],colours[v])
            for r,(u,v) in enumerate(transition)}

def automaton(k):
    rows = classes(k)
    sets = [frozenset(rows)]
    lookup = {sets[0]:0}
    steps = []
    for s in sets:
        children = []
        for b in (0,1):
            z = frozenset(rows[r][b] for r in s)
            if len(z) == 1:
                children.append(-1)
            else:
                if z not in lookup:
                    lookup[z] = len(sets)
                    sets.append(z)
                children.append(lookup[z])
        steps.append(children)
        if len(sets)>200000:
            raise RuntimeError('200000 states')
    # Merge states with the same future stopping-time distributions.
    colours = [0] * len(steps)
    while True:
        ids, refined = {}, []
        for a,b in steps:
            key = tuple(sorted(-1 if i<0 else colours[i] for i in (a,b)))
            refined.append(ids.setdefault(key,len(ids)))
        if refined == colours:
            return len(rows), len(steps), list(ids)
        colours = refined

def check(k,z,limit):
    regs, count, edges = automaton(k)
    n = len(edges)
    # Rational upper solution by iterating an inequality with upward rounding.
    # If v0 bounds the residual moment and z^k v0 <= 2^k, the vocabulary bound holds.
    scale = 10**15
    def supersolution(x,mean=False):
        v = [0]*n
        for _ in range(limit):
            w = []
            for i,j in edges:
                total = sum(v[r] if r>=0 else (0 if mean else scale) for r in (i,j))
                w.append((total*x.numerator+2*x.denominator-1)//(2*x.denominator)
                         +(scale if mean else 0))
            if w==v:
                return Q(v[0],scale)
            v=w
        raise RuntimeError('iteration limit')
    mean = supersolution(Q(1),True)
    moment = supersolution(z)
    print(k,regs,count,n,'E[L]<=',mean,'cost/bit<=',float(1+mean/k),
          'z',z,'moment<=',moment,'pass',z**k*moment<=2**k,flush=True)

if __name__=='__main__':
    for k in map(int,sys.argv[2:]):
        check(k,Q(sys.argv[1]),2000)
