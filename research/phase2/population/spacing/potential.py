"""Generate the three packed integer potentials used in the Lean certificate.

Run with python3 -I potential.py. The Lean proof independently checks every
transition and does not depend on this generator or its search procedure.
"""
from pathlib import Path
import sys


def tile(v, a):
    # v has four two-bit groups, oldest row in the low bits. Within
    # a pair, the earlier (western) letter occupies the higher bit.
    # a gives the two new parent letters. Grow the next four pairs.
    ys = [a]
    for r in range(4):
        p = v >> (2*r)
        a = (p ^ (2*p | (a >> 1) | a)) & 3
        ys.append(a)
    return ys, sum(y << (2*i) for i, y in enumerate(ys[:4]))


def score(ys, alt):
    # Against the pair 10 if alt is one, otherwise against 00.
    return sum(((a >> 1) ^ alt) + (a & 1) for a in ys)


def end(v, alt):
    # The last parent letter is black. Four all-white pairs follow.
    # At the r-th pair after that, only rows r through 4 remain.
    c = 0
    for r in range(5):
        ys, v = tile(v, 2 if r == 0 else 0)
        c += ((ys[r] >> 1) ^ alt) + score(ys[r+1:], alt)
    return c


def compute(fn, step, alt):
    edges = [[(n, score(ys, alt)) for a in range(4) for ys, n in [tile(v, a)]]
             for v in range(256)]
    start = [end(v, alt) for v in range(256)]
    # Allow the right boundary now or any number of pairs later. Debit
    # the desired asymptotic increment for every additional pair.
    v = start
    while True:
        w = [fn(b, fn(cost-step+v[n] for n,cost in opts))
             for b, opts in zip(start, edges)]
        if v == w:
            break
        v = w
    ys, z = tile(0, 3)
    assert min(v) >= 0 and max(v) < 32
    assert score(ys, alt) + v[z] - step == (11 if alt else 19)
    return hex(sum(x << (i*5) for i, x in enumerate(v)))


if __name__ == '__main__':
    for name, fn, step, alt in [('lower', min, 4, 1), ('upper', max, 6, 1),
                                ('blackUpper', max, 6, 0)]:
        answer = compute(fn, step, alt)
        if len(sys.argv) == 2:
            code = Path(sys.argv[1]).read_text()
            assert f'def {name} (s : State) : Nat := ({answer} >>> (5 * index s)) % 32' in code
            print(name, 'matched Lean potential')
        else:
            print(name, answer)
