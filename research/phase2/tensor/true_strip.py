"""Obstructions from full-lattice periodic patterns, and a true sharpness check.
Run with python-sat. A bit in position i of a lookup table is its value at i.
"""
import json
from itertools import product
from collections import defaultdict
from pysat.solvers import Solver

def periodic(q):
    # Recurrence in whole q-periodic vertical words, one column west per step.
    m=(1<<q)-1
    def nxt(z):
        a,b = z&m, z>>q
        l= ((a>>1)|((a&1)<<(q-1))) ^ (a|b)
        return (a<<q)|l
    seen=bytearray(1<<(2*q))
    for z in range(len(seen)):
        if seen[z]: continue
        u=z
        while not seen[u]:
            seen[u]=1
            u=nxt(u)
        if seen[u]==1:
            cyc=[u]
            v=nxt(u)
            while v!=u:
                cyc.append(v)
                v=nxt(v)
            # Reverse into spatial order. Check the forward translation again.
            C=[x&m for x in reversed(cyc)]
            k=len(C)
            for j in range(k):
                assert ((C[j]>>1)|((C[j]&1)<<(q-1)))==C[j-1]^(C[j]|C[(j+1)%k])
                yield C[j:]+C[:j]
        u=z
        while seen[u]==1:
            seen[u]=2
            u=nxt(u)

def forbidden(d,q,orbits):
    m=1<<(d-1)
    L=1<<(m-1)
    allcodes=(1<<L)-1
    # Bit j means lookup 2j. Compute truth table columns without testing candidate codes.
    masks=[0]
    for i in range(1,m):
        run=1<<(i-1)
        masks.append((((1<<run)-1)<<run)*(allcodes//((1<<(2*run))-1)))
    by_left=defaultdict(dict)
    for ring in orbits:
        rows=tuple(sum(((ring[j%len(ring)]>>t)&1)<<(j-1) for j in range(1,d+1)) for t in range(q))
        by_left[ring[0]][rows]=ring
    covered=0
    witnesses=[]
    for paths in by_left.values():
        items=list(paths.items())
        for i,(u,p) in enumerate(items):
            for v,r in items[:i]:
                if any(((a^b)&(m-1))==0 for a,b in zip(u,v)):continue
                allowed=allcodes
                for a,b in zip(u,v):
                    parity=masks[a%(m)]^masks[b%(m)]
                    allowed &= parity if ((a^b)&m) else ~parity
                    if not allowed: break
                if allowed & ~covered:
                    witnesses.append((p,r,(allowed&~covered).bit_count()))
                    covered |= allowed
    return covered,witnesses

def mux_sharp(n):
    # Full causal cones from tick 0 positions 1-n..n+3 to the 5-cell strip.
    lo=1-n; hi=n+3
    def cell(z,t,i):return 1+(z*n+t)*(hi-lo+1)+i-lo
    with Solver(name='cadical195') as solver:
        def forbid(lit,bits):
            solver.add_clause([-l if v else l for l,v in zip(lit,bits)])
        for t in range(n):
            for z in range(2):
                for i in range(lo+t+1,hi-t):
                    if t==n-1: break
                    for a,b,c in product((0,1),repeat=3):
                        forbid([cell(z,t,i+s) for s in (-1,0,1)]+[cell(z,t+1,i)],(a,b,c,1^(a^(b|c))))
            for v in (0,1):forbid([cell(z,t,0) for z in range(2)],(v,1-v))
            for bits in product((0,1),repeat=8):
                a,b,c,y,A,B,C,Y=bits
                if y^(c if a else b)^Y^(C if A else B):
                    forbid([cell(z,t,j) for z in range(2) for j in range(1,5)],bits)
        for abc in product((0,1),repeat=3):
            forbid([cell(z,n-1,j) for z in range(2) for j in range(1,4)],abc+abc)
        if not solver.solve():return None
        model=set(solver.get_model())
        rows=[[i for i in range(lo,hi+1) if cell(z,0,i) in model] for z in range(2)]
    # Whole unbounded white-extended truth-table replay
    def history(on):
        on=set(on)
        for t in range(n):
            a,b,c,y=(i in on for i in range(1,5))
            yield (0 in on,y^(c if a else b)),(a,b,c)
            on={i for i in range(lo-t-1,hi+t+2)
                if (30 >> (4*(i-1 in on)+2*(i in on)+(i+1 in on)))&1}
    for (x,a),(y,b) in zip(*map(history,rows)):assert x==y and a!=b
    return rows

if __name__=='__main__':
    result={'mux_witnesses':{n:mux_sharp(n) for n in (13,14)},'ring':{}}
    cover=defaultdict(int)
    for q in range(1,11):
        orbits=list(periodic(q))
        by_d={}
        for d in range(2,6):
            c,w=forbidden(d,q,orbits)
            cover[d]|=c
            by_d[d]=dict(ruled_out=cover[d].bit_count(),witnesses=w)
        result['ring'][q]=dict(points=len(orbits),counts=by_d)
    print(json.dumps(result,separators=(',',':')))
