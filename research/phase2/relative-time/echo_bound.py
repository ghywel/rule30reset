"""Certify a bound on the fraction of arrivals with two white eastern cells.

Each column below is a bit vector over all choices of the common western
bits. Unresolved passages are charged the most expensive next state.
Run with rule30-python echo_bound.py 1 2 3 4 5 6.
"""
import argparse
from fractions import Fraction
from itertools import product
from math import lcm
import json


def step(row):
    return [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]


def transfer(horizon):
    west_width = horizon+1
    size = 1 << west_width
    full = (1 << size)-1
    west = [sum(1 << i for i in range(size) if (i >> k) & 1)
            for k in range(west_width)]
    tails = [[full if (word >> j) & 1 else 0 for j in range(horizon+1)]
             for word in range(1 << (horizon+1))]
    states = [set() for _ in range(4)]
    for white, black in product(range(len(tails)), repeat=2):
        q = west + [0, 0] + tails[white]
        b = west + [0, full] + tails[black]
        unresolved = full
        counts = [0]*4
        for lag in range(1,horizon+1):
            q, b = step(q), step(b)
            centre = west_width-lag
            crossing = unresolved & (q[centre] ^ b[centre]) & ~q[centre-1]
            # Orient the next two eastern cells by the copy white at site 0.
            first = (q[centre+1] & ~q[centre]) | (b[centre+1] & q[centre])
            second = (q[centre+2] & ~q[centre]) | (b[centre+2] & q[centre])
            for s in range(4):
                matching = (first if s & 1 else ~first) & (second if s & 2 else ~second)
                counts[s] += (crossing & matching).bit_count()
            unresolved ^= crossing
        assert sum(counts)+unresolved.bit_count() == size
        states[white & 3].add((*counts,unresolved.bit_count()))
    return size, states


def certificate(horizon):
    from scipy.optimize import linprog
    size, states = transfer(horizon)
    # The solver suggests four relative potentials. Acceptance below uses
    # only integer arithmetic, including the worst unresolved continuation.
    equations, rhs = [], []
    for i, actions in enumerate(states):
        for row in sorted(actions):
            for end in range(4):
                coeff = list(row[:4])
                coeff[i] -= size
                coeff[end] += row[4]
                equations.append([-size,*coeff])
                rhs.append(-size if i == 0 else 0)
    sol = linprog([1,0,0,0,0],A_ub=equations,b_ub=rhs,
                  bounds=[(None,None)]*4+[(0,0)],method='highs')
    if not sol.success:
        raise RuntimeError(sol.message)
    rational = [Fraction(float(x)).limit_denominator(100000) for x in sol.x[1:]]
    denom = lcm(*(x.denominator for x in rational))
    p = [int(x*denom) for x in rational]
    max_score = max((size*denom if i == 0 else 0) - size*p[i]
                    + sum(n*x for n,x in zip(row[:4],p)) + row[4]*max(p)
                    for i, actions in enumerate(states) for row in actions)
    ceiling = Fraction(max_score,size*denom)
    return {'ticks':horizon,'distinct transition counts':[len(x) for x in states],
            'integer potentials':p,'potential denominator':denom,
            'bad-type upper bound':str(ceiling),'age-two lower bound':str(1-ceiling/2)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('horizon',type=int,nargs='+')
    args = parser.parse_args()
    for horizon in args.horizon:
        if horizon < 1:
            raise ValueError('positive horizon required')
        print(json.dumps(certificate(horizon)),flush=True)
