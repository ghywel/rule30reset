"""Write the negation of one step of the backwards 101 decoder as DIMACS.

Two independent width-15 trajectories with free exterior at each step.
The 13 inside triples give the observations. State keeps 14 exact bits
and the OR of the last two. Only this finite implication uses SAT.
"""
from itertools import product

clauses = []
variables = 0


def fresh():
    global variables
    variables += 1
    return variables


def gate(f, *v):
    y = fresh()
    for bits in product((0, 1), repeat=len(v)):
        # The clause applies only to the selected input tuple.
        clauses.append([(-x if b else x) for x, b in zip(v, bits)]
                       + [y if f(*bits) else -y])
    return y


def equal(a, b):
    assert len(a) == len(b)
    for x, y in zip(a, b):
        clauses.extend([[x, -y], [-x, y]])


def state(row):
    return row[:14] + [gate(lambda a, b: a | b, *row[-2:])]


def history():
    row = [fresh() for _ in range(15)]
    obs = []
    for t in range(6):
        obs += [gate(lambda a, b, c: a and not b and c, *row[i:i+3])
                for i in range(13)]
        if t == 5:
            current = state(row)
        padded = [fresh()] + row + [fresh()]
        row = [gate(lambda a, b, c: a ^ (b | c), *padded[i:i+3])
               for i in range(15)]
    return obs, current, state(row)


if __name__ == '__main__':
    a, s, u = history()
    b, r, v = history()
    equal(a, b)
    equal(u, v)
    clauses.append([gate(lambda x, y: x ^ y, i, j) for i, j in zip(s, r)])
    print('p cnf', variables, len(clauses))
    for clause in clauses:
        print(*clause, 0)
