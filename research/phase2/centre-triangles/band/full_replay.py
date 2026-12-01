"""Independent full-width replay (NetworkX) of the horizontal white-base test."""
from collections import deque
from math import gcd
from argparse import ArgumentParser

import networkx as nx


def replay(width, length):
    # Words are written in reading order, most significant bit at the west.
    graph = nx.DiGraph()
    forbidden = "0" * length
    for n in range(1 << width):
        word = format(n, f"0{width}b")
        if forbidden not in word:
            graph.add_node(word)
    for word in list(graph):
        for west in "01":
            for east in "01":
                padded = west + word + east
                # Rule 30's four black neighbourhoods in Wolfram order.
                nxt = "".join("1" if padded[k:k+3] in ("100", "011", "010", "001")
                              else "0" for k in range(width))
                if nxt in graph:
                    graph.add_edge(word, nxt)

    cycles = []
    for group in nx.strongly_connected_components(graph):
        start = min(group)
        if len(group) == 1 and not graph.has_edge(start, start):
            continue
        queue = deque([start])
        depth = {start: 0}
        period = 0
        while queue:
            u = queue.popleft()
            for v in graph[u]:
                if v not in group:
                    continue
                if v not in depth:
                    depth[v] = depth[u] + 1
                    queue.append(v)
                else:
                    period = gcd(period, depth[u] + 1 - depth[v])
        assert period > 0 and len(depth) == len(group)
        rigid = []
        for j in range(width - 1):
            pairs = [set() for _ in range(period)]
            for word, d in depth.items():
                pairs[d % period].add(word[j:j+2])
            if all(len(p) == 1 for p in pairs):
                rigid.append(j)
        cycles.append((len(group), period, rigid))
    cycles.sort()
    print(f"width={width} base={length} legal={len(graph)} recurrent={len(cycles)}")
    for size, period, rigid in cycles:
        print(f"  size={size} period={period} fixed_pair_offsets={rigid}")
    return all(rigid for _, _, rigid in cycles)


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("width", type=int)
    cli.add_argument("base", type=int)
    arguments = cli.parse_args()
    print("every_component_has_a_rigid_pair =", replay(arguments.width, arguments.base))
