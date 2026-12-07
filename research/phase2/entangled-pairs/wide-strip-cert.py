"""Prove or query final-strip uniqueness using only two observed endpoint words."""
import argparse
from collections import deque
from itertools import product
from pathlib import Path


def rule(l, c, r):
    return l ^ (c | r)


def seed_rows(d, ticks):
    row = 1 << (ticks+d+2)
    result = []
    for _ in range(ticks+1):
        result.append((row >> (ticks+2)) % (1 << (d+1)))
        row = (row << 1) ^ (row | (row >> 1))
    return result


def certify(d, ticks, cnf=None):
    rows = seed_rows(d, ticks)
    width = d+1
    count = width*(ticks+1)
    # Domain bit 1 means white possible, bit 2 means black possible.
    dom = [3]*count
    for t, row in enumerate(rows):
        dom[t*width] = 1 << (row & 1)
        dom[t*width+d] = 1 << (row >> d)
    gates = []
    for t in range(ticks):
        start = t*width
        for i in range(1,d):
            gates.append((start+i-1,start+i,start+i+1,start+width+i))
        if rows[t] >> d:
            dom[start+d-1] = 1 << (1-(rows[t+1] >> d))
    inputs = dom.copy()
    adjacent = [[] for _ in dom]
    for k,gate in enumerate(gates):
        for v in gate:
            adjacent[v].append(k)
    table = {}
    tuples = [(1<<l,1<<c,1<<r,1<<rule(l,c,r)) for l,c,r in product(range(2),repeat=3)]
    for key in product((1,2,3), repeat=4):
        fits = [z for z in tuples if all(a&b for a,b in zip(z,key))]
        table[key] = tuple(sum(set(z[j] for z in fits)) for j in range(4))
    queue = deque(range(len(gates)))
    marked = set(queue)
    while queue:
        k = queue.popleft()
        marked.remove(k)
        gate = gates[k]
        prior = tuple(dom[v] for v in gate)
        fresh = table[prior]
        for v,old,new in zip(gate,prior,fresh):
            assert new
            if new != old:
                dom[v]=new
                for other in adjacent[v]:
                    if other not in marked:
                        marked.add(other)
                        queue.append(other)
    end = dom[-width:][1:d]
    assert all(val & (1<<((rows[-1]>>(i+1))&1)) for i,val in enumerate(end))
    print(f"gap {d}, age {ticks}: {end.count(3)} of {d-1} ambiguous after local propagation;",
          f"actual interior {hex((rows[-1]>>1)%(1<<(d-1)))}", flush=True)
    if cnf:
        # All clauses come directly from endpoint observations and the
        # truth table. Derived unit clauses from the propagation are omitted.
        clauses = [[v+1 if val==2 else -(v+1)] for v,val in enumerate(inputs) if val!=3]
        for gate in gates:
            for l,c,r in product(range(2),repeat=3):
                invalid = (l,c,r,1-rule(l,c,r))
                clauses.append([-(v+1) if bit else v+1 for v,bit in zip(gate,invalid)])
        clauses.append([-(ticks*width+i+1) if (rows[-1]>>i)&1 else ticks*width+i+1
                        for i in range(1,d)])
        with Path(cnf).open("w",newline="\n") as f:
            f.write(f"p cnf {count} {len(clauses)}\n")
            for clause in clauses:
                f.write(" ".join(map(str,clause))+" 0\n")
    return end.count(3)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("gap",type=int)
    p.add_argument("age",type=int)
    p.add_argument("--cnf")
    args=p.parse_args()
    certify(args.gap,args.age,args.cnf)
