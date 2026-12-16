#!/usr/bin/env python3
"""Exact finite graphs for vertical strips avoiding horizontal 101.

Run with python3 -B strips.py. Columns are numbered from 0 on the left.
All 2^w words are considered at every width w = 3,...,16. Each vertex is
a 101-free word. An edge advances one tick and lands at another vertex.

outside: supply arbitrary left and right neighbours afresh at every tick.
free:    discard both endpoint equations, allowing arbitrary output bits.
Every physical trajectory is allowed in both graphs. The converse is unused.

Within a strongly connected component the gcd of directed cycle lengths
gives its phase classes. A column is fixed by phase iff its bit is constant
in each class. The test applies to all paths that stay in the component,
including ones that branch. A star marks a bit that varies within a phase.
"""

from collections import deque
from itertools import product
from math import gcd


def advance(row):
    """Only the interior of the given row is updated."""
    return "".join(str(int(l) ^ (int(c) | int(r)))
                   for l, c, r in zip(row, row[1:], row[2:]))


def graph(width, mode):
    rows = (format(i, f"0{width}b") for i in range(1 << width))
    edges = {row: () for row in rows if "101" not in row}
    for row in edges:
        children = set()
        for left, right in product("01", repeat=2):
            if mode == "outside":
                child = advance(left + row + right)
            else:
                child = left + advance(row) + right
            if child in edges:
                children.add(child)
        edges[row] = tuple(sorted(children))
    return edges


def components(edges):
    """Kosaraju's two passes, using stacks to avoid a recursion limit."""
    reverse = {x: [] for x in edges}
    for x, targets in edges.items():
        for y in targets:
            reverse[y].append(x)
    order, seen = [], set()
    for start in edges:
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(edges[start]))]
        while stack:
            x, children = stack[-1]
            y = next(children, None)
            if y is None:
                order.append(x)
                stack.pop()
            elif y not in seen:
                seen.add(y)
                stack.append((y, iter(edges[y])))
    seen.clear()
    for start in reversed(order):
        if start in seen:
            continue
        part = {start}
        todo = [start]
        while todo:
            for y in reverse[todo.pop()]:
                if y not in seen and y not in part:
                    part.add(y)
                    todo.append(y)
        seen.update(part)
        yield part


def analyse(edges, part):
    """Internal edges only. Every step increments the phase modulo d."""
    inside = {x: [y for y in edges[x] if y in part] for x in part}
    first = min(part)
    depth, todo = {first: 0}, deque([first])
    d = 0
    while todo:
        x = todo.popleft()
        for y in inside[x]:
            if y not in depth:
                depth[y] = depth[x] + 1
                todo.append(y)
            d = gcd(d, depth[x] + 1 - depth[y])
    assert d > 0 and len(depth) == len(part)
    phases = [[] for _ in range(d)]
    for x in part:
        phases[depth[x] % d].append(x)
        assert all((depth[y] - depth[x] - 1) % d == 0 for y in inside[x])
    # Every internal cycle length is divisible by d by telescoping. Conversely,
    # return from y to first along any path. The two walks using the paths to
    # x then y, or directly to y, differ by depth[x]+1-depth[y].
    words = ["".join(bits[0] if len(set(bits)) == 1 else "*"
                     for bits in zip(*phase)) for phase in phases]
    assert all(len(word) == len(first) for word in words)
    fixed = {i for i, bits in enumerate(zip(*words)) if "*" not in bits}
    pairs = {i for i in range(1, len(first) - 2) if {i, i + 1} <= fixed}
    count = sum(map(len, inside.values()))
    simple = all(len(targets) == 1 for targets in inside.values())
    assert simple == (len(part) == d)
    mask = "".join("+" if i in fixed else "-" for i in range(len(first)))
    return len(part), count, d, simple, mask, pairs, words


def run(mode):
    print(f"\n{mode}: each SCC shows vertices/edges/gcd, C=simple cycle, B=branching")
    print("Column masks: + fixed in every phase, - variable in at least one.")
    reported = set()
    for width in range(3, 17):
        edges = graph(width, mode)
        parts = list(components(edges))
        assert sum(map(len, parts)) == len(edges)
        cyclic = sorted((p for p in parts if len(p) > 1 or min(p) in edges[min(p)]),
                        key=min)
        results = [analyse(edges, p) for p in cyclic]
        common = set.intersection(*(r[5] for r in results))
        successes = {"some interior pair per SCC": all(r[5] for r in results),
                     "common interior pair": bool(common),
                     "only simple cycles": all(r[3] for r in results)}
        summary = " ".join(f"{n}/{m}/{d}{'C' if c else 'B'} {mask}"
                           for n, m, d, c, mask, _, _ in results)
        print(f"w={width:2} V={len(edges)} E={sum(map(len, edges.values()))} "
              f"SCC={len(parts)} cyclic={len(cyclic)} common_pair_starts={sorted(common)}")
        print(f"  {summary}")
        new = [s for s, ok in successes.items() if ok and s not in reported]
        if new:
            print("  First success for " + ", ".join(new))
            for _, _, _, _, _, pairs, words in results:
                print(f"    pair_starts={sorted(pairs)} phases=" + " ".join(words))
            reported.update(new)
    for name in successes:
        if name not in reported:
            print("  No success through width 16 for " + name)


if __name__ == "__main__":
    for model in ("outside", "free"):
        run(model)
