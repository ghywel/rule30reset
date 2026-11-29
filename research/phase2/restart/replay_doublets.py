"""Independent scalar replay of the six-site temporal doublet certificate.

Run with Python 3 and NetworkX. Words are written west to east. A digit bans
the temporal doublet of that colour, and '?' imposes no temporal ban. Every
site in the word takes a physical Rule 30 step. Only the two cells outside
the word are chosen freely at each step.
"""

from functools import cache
from itertools import product

import networkx as nx


@cache
def physical_steps(width):
    successors = {}
    for row in product("01", repeat=width):
        before = "".join(row)
        outputs = set()
        for left, right in product("01", repeat=2):
            extended = left + before + right
            after = "".join(
                str((30 >> int(extended[j : j + 3], 2)) & 1)
                for j in range(width)
            )
            outputs.add(after)
        successors[before] = outputs
    return successors


def strip_graph(pattern):
    graph = nx.DiGraph()
    for before, outputs in physical_steps(len(pattern)).items():
        graph.add_node(before)
        for after in outputs:
            if all(a != ban or b != ban for a, b, ban in zip(before, after, pattern)):
                graph.add_edge(before, after)
    return graph


def periodic_pair(component, width):
    """Find an adjacent pair fixed at each phase of the recurrent component.

    From one row, iterate the set reached in exactly n steps until a set
    repeats. In a finite strongly connected graph these eventual frontiers
    are its cyclic classes. A rigid pair reads one value over each frontier.
    This calculation uses no period formula or certificate data.
    """
    reached = frozenset([next(iter(component))])
    seen = {}
    history = []
    while reached not in seen:
        seen[reached] = len(history)
        history.append(reached)
        reached = frozenset(v for u in reached for v in component[u])
    phases = history[seen[reached] :]
    return any(
        all(len({row[j : j + 2] for row in phase}) == 1 for phase in phases)
        for j in range(width - 1)
    )


def retained_components(pattern):
    graph = strip_graph(pattern)
    width = len(pattern)
    retained = []
    for rows in nx.strongly_connected_components(graph):
        component = graph.subgraph(rows)
        if not component.number_of_edges():
            continue
        if any(not any(row[j : j + 2] == "11" for row in rows) for j in range(width - 1)):
            continue
        if not periodic_pair(component, width):
            retained.append((len(rows), component.number_of_edges()))
    return sorted(retained)


def main():
    exclusions = ("101", "111", "000?", "0011", "1100", "0010??")
    for pattern in exclusions:
        retained = retained_components(pattern)
        assert not retained, (pattern, retained)
        print(pattern, "excluded")

    # The physically evolved right padding may extend beyond the six bans.
    for word in map("".join, product("01", repeat=6)):
        assert any(pattern.rstrip("?") in word for pattern in exclusions), word
    print("all 64 six-site assignments covered")

    for west in range(9):
        east = 8 - west
        pattern = "?" * west + "01001" + "?" * east
        retained = retained_components(pattern)
        assert retained, (west, east)
        print(f"01001 + ({west}, {east}): (rows, internal edges) = {retained}")


if __name__ == "__main__":
    main()
