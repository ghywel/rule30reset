"""Full two-history replay using literal neighbourhoods and NetworkX (I389)."""
from collections import Counter, defaultdict
from math import gcd

import networkx as nx


def black_table(word):
    return "".join("1" if word[i:i+3] in {"001","010","011","100"} else "0"
                   for i in range(len(word)-2))


def replay(width):
    words = [format(i, f"0{width}b") for i in range(1 << width)]
    by_record = defaultdict(list)
    children = {}
    for word in words:
        record = tuple(i for i in range(width-2) if word[i:i+3] == "000")
        by_record[record].append(word)
        children[word] = {black_table(a+word+b) for a in "01" for b in "01"}
    graph = nx.DiGraph()
    for group in by_record.values():
        graph.add_nodes_from((a,b) for a in group for b in group)
    for a,b in list(graph):
        graph.add_edges_from(((a,b),(x,y)) for x in children[a] for y in children[b]
                             if (x,y) in graph)
    records = []
    for cc in nx.strongly_connected_components(graph):
        root = min(cc)
        if len(cc) == 1 and not graph.has_edge(root,root):
            continue
        sub = graph.subgraph(cc)
        depths = nx.single_source_shortest_path_length(sub,root)
        period = 0
        for u,v in sub.edges:
            period = gcd(period, depths[u]+1-depths[v])

        def mask(word,j):
            return word[j:j+2] if word[j] == "0" else "1*"

        fixed = []
        equal = []
        functional = []
        for j in range(width-1):
            relation = {(mask(a,j),mask(b,j)) for a,b in cc}
            if all(old == new for old,new in relation):
                equal.append(j)
            if (len(relation) == len({a for a,_ in relation})
                    or len(relation) == len({b for _,b in relation})):
                functional.append(j)
            for layer in (0,1):
                phases = defaultdict(set)
                for pair,level in depths.items():
                    phases[level % period].add(mask(pair[layer],j))
                if all(len(v) == 1 for v in phases.values()):
                    fixed.append((layer,j))
        records.append((len(cc),period,equal,fixed,functional))
    print(f"{len(graph)} states, {len(records)} recurrent components")
    for size,period,equal,fixed,functional in sorted(records):
        print(f"size={size} period={period} equal={equal} first_periodic={fixed[:1]} "
              f"functional={functional}")
    assert all(equal or fixed or functional for _,_,equal,fixed,functional in records)
    if width == 9:
        # These are the precise western-bond facts used in the finite deadline.
        periodic_west = Counter(period for _,period,_,fixed,_ in records if (0,0) in fixed)
        remaining = [(size, equal) for size,_,equal,fixed,_ in records if (0,0) not in fixed]
        assert len(graph) == 78000 and len(records) == 16
        assert periodic_west == {1: 2, 2: 3, 5: 8, 10: 2}
        assert len(remaining) == 1 and remaining[0][0] == 992 and 0 in remaining[0][1]


if __name__ == "__main__":
    replay(9)
