"""Derive the four six-bit state masks checked by FalseLimit.lean."""
from itertools import product

def tag(bits):
    return sum(bit << j for j, bit in enumerate(bits))

def edges(state):
    a, b, d, u, e, f = state
    if not (d or u):
        return
    for c, v, g in product((0, 1), repeat=3):
        if a and b and c:
            continue
        if d != (u ^ (e & v)):
            continue
        if not (u or v):
            continue
        yield (not a and b != c), (b, c, u, v, a ^ d ^ (e | f), e ^ (f | g))

def successors(states, marker=False):
    return {child for state in states for hit,child in edges(state) if hit or not marker}

seen = successors(product((0, 1), repeat=6), True)
while True:
    new = successors(seen) - seen
    if not new:
        break
    seen |= new
twice = successors(seen, True)
penult = successors(twice)
dead = successors(penult)
assert not successors(dead)
for name, states in dict(seen=seen, twice=twice, penult=penult, dead=dead).items():
    print(name, len(states), sum(1 << tag(x) for x in states))
