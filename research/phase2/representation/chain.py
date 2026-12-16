"""Maximum number of cyclic components on a path of the width-11 graph."""
from strips import graph, components

edges = graph(11, 'outside')
parts = list(components(edges))
index = {x:i for i, p in enumerate(parts) for x in p}
chain = [0]*len(parts)
for i, p in reversed(list(enumerate(parts))):
    exits = {index[y] for x in p for y in edges[x] if y not in p}
    assert all(k > i for k in exits)
    cyclic = len(p) > 1 or min(p) in edges[min(p)]
    chain[i] = int(cyclic) + max((chain[k] for k in exits), default=0)
    if cyclic:
        print(min(p), len(p), chain[i])
print("maximum",max(chain))
