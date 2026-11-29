"""Count finite observations compatible with both one-tick boundary bits."""
from itertools import product
from collections import Counter


def step(mask, observed):
    result = 0
    for pair in range(4):
        if mask & (1 << pair):
            middle, right = divmod(pair, 2)
            left = observed ^ (middle | right)
            result |= 1 << (2 * left + middle)
    return result


def counts(length):
    population = Counter({15: 1})
    for n in range(length + 1):
        yield sum(v for m, v in population.items() if m & 3 and m & 12)
        updated = Counter()
        for m, v in population.items():
            for bit in (0, 1):
                updated[step(m, bit)] += v
        population = updated


def direct(n):
    labels = {}
    for cells in product(range(2), repeat=n + 2):
        output = tuple(l ^ (m | r) for l, m, r in zip(cells, cells[1:], cells[2:]))
        labels[output] = labels.get(output, 0) | (1 << cells[0])
    return sum(label == 3 for label in labels.values())


if __name__ == "__main__":
    import sympy as sp
    matrix = sp.Matrix(16, 16, lambda i, j: sum(step(i, b) == j for b in (0, 1)))
    final = sp.Matrix([int(bool(m & 3 and m & 12)) for m in range(16)])
    z = sp.symbols("z")
    generating = sp.factor(((sp.eye(16) - z * matrix).inv() * final)[15])
    series = list(counts(64))
    assert series[:13] == [direct(n) for n in range(13)]
    print("Counts n=0..16:", series[:17])
    print("Generating function:", generating)
    print("Mean minimum observed length:", generating.subs(z, sp.Rational(1, 2)))
    print("Positive real poles:", [float(x) for x in sp.polys.polytools.real_roots(
        sp.denom(generating)) if x > 0])
