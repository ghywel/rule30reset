"""Check the marker lemma on a finite superset of all possible false passes.

State just before consuming tick t: two successive errors, E, F, the
last at most two trial bits, and the number of markers so far. The site
+3 is chosen freely each tick. Each real orbit therefore gives a path.
Only a passing transition can certify a second marker already present
*before* reading its bit, as the lemma discards the last tested bit.
"""
from itertools import product


def check():
    todo = [(1, u, e, f, '', 0) for u, e, f in product(range(2), repeat=3)]
    seen = set()
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        d, u, e, f, suffix, count = state
        for a, v, g in product(range(2), repeat=3):
            if d != (u ^ (e & v)):
                continue
            word = suffix + str(a)
            if word == '111':
                continue
            if count > 1:
                raise ValueError('Two markers before a final pass', state)
            markers = count + int(word in ('001', '010'))
            nxt_e = (a ^ d) ^ (e | f)
            nxt_f = e ^ (f | g)
            todo.append((u, v, nxt_e, nxt_f, word[-2:], markers))
    print(len(seen), 'reachable states, no second marker before the final pass')


if __name__ == '__main__':
    check()
