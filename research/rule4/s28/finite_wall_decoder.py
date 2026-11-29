"""Exact forcing length of a T-bit past from a fair final east prefix.

Run with python finite_wall_decoder.py T. The state space grows with T.
Words, including wall labels, run in physical order (earliest tick first).
"""
import argparse
from collections import deque
from itertools import product

import sympy as sp


def next_row(row):
    return tuple(left ^ (centre | right) for left, centre, right in zip(row, row[1:], row[2:]))


def wall_label(window, ticks):
    # The initial window starts at site 1-T. Its west edge moves east at
    # each iteration of next_row, so we can read the centre at every tick.
    label = []
    for t in range(ticks):
        label.append(window[ticks - 1 - t])
        window = next_row(window)
    return tuple(label)


def central_output(window, ticks):
    for _ in range(ticks):
        window = next_row(window)
    return window[0]


def canonical(labels):
    # Only equality of labels matters when asking if the whole word is forced.
    names = {}
    return tuple(names.setdefault(label, len(names)) for label in labels)


def decoder(ticks):
    windows = list(product(range(2), repeat=2 * ticks))
    index = {window: k for k, window in enumerate(windows)}
    backwards = [[], []]
    for terminal in windows:
        # The T-step rule is permutive in the leftmost initial cell.
        y = central_output((0,) + terminal, ticks)
        for bit in range(2):
            backwards[bit].append(index[(bit ^ y,) + terminal[:-1]])

    initial = canonical(wall_label(w, ticks) for w in windows)
    states = {initial: 0}
    queue = deque([initial])
    edges = []
    while queue:
        state = queue.popleft()
        successors = []
        for inverse in backwards:
            target = canonical(state[k] for k in inverse)
            if max(target) == 0:
                successors.append(-1)
            else:
                if target not in states:
                    states[target] = len(states)
                    queue.append(target)
                successors.append(states[target])
        edges.append(successors)
    return edges


def quotient(edges):
    # For counts, a state only needs the multiset of its two successor classes.
    classes = [0] * len(edges)
    while True:
        keys = {}
        refined = []
        for i, successors in enumerate(edges):
            pair = sorted(classes[j] if j >= 0 else -1 for j in successors)
            key = (classes[i], *pair)
            refined.append(keys.setdefault(key, len(keys)))
        if refined == classes:
            break
        classes = refined
    matrix = sp.zeros(max(classes) + 1)
    for group in range(matrix.rows):
        for target in edges[classes.index(group)]:
            if target >= 0:
                matrix[group, classes[target]] += 1
    return matrix


def direct(ticks, length):
    labels = {}
    for row in product(range(2), repeat=length + 2 * ticks):
        label = wall_label(row[:2 * ticks], ticks)
        for _ in range(ticks):
            row = next_row(row)
        labels.setdefault(row, set()).add(label)
    return sum(len(possible) > 1 for possible in labels.values())


def main(ticks):
    edges = decoder(ticks)
    matrix = quotient(edges)
    print(f"Reachable live states {len(edges)}, counting classes {matrix.rows}", flush=True)
    column = sp.ones(matrix.rows, 1)
    for n in range(9):
        assert column[0] == direct(ticks, n)
        column = matrix * column
    z = sp.symbols("z")
    # Solve for just the starting coordinate by Cramer's rule.
    coefficients = sp.eye(matrix.rows) - z * matrix
    numerator = coefficients.copy()
    numerator[:, 0] = sp.ones(matrix.rows, 1)
    series = sp.factor(sp.cancel(numerator.det(method="domain-ge") /
                                 coefficients.det(method="domain-ge")))
    print("Count generating function:", series)
    print("Mean minimum observed length:", series.subs(z, sp.Rational(1, 2)))
    print("Direct physical prefix counts agree at lengths 0 through 8.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ticks", type=int)
    args = parser.parse_args()
    if args.ticks < 1:
        parser.error("ticks must be positive")
    main(args.ticks)
