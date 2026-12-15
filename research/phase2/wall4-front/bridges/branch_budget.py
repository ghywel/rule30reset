"""How often can the next kick remain undecided in I246's factor cover?
Input is the decimal word list from gptIntel_k84_strip.cpp strip 22 56 35.
Every bound includes an exact path or cycle and an integer upper certificate.
"""
import sys
from fractions import Fraction
from collections import defaultdict
from pathlib import Path
from hashlib import sha256


def components(graph):
    """Kosaraju with explicit stacks."""
    rev = defaultdict(list)
    for u, edges in graph.items():
        for v in edges:
            rev[v].append(u)
    seen, order = set(), []
    for u in sorted(graph):
        todo = [(u, False)]
        while todo:
            v, done = todo.pop()
            if done:
                order.append(v)
            elif v not in seen:
                seen.add(v)
                todo.append((v, True))
                todo.extend((w, False) for w in graph[v])
    seen.clear()
    for u in reversed(order):
        if u in seen:
            continue
        part, todo = set(), [u]
        while todo:
            v = todo.pop()
            if v in seen:
                continue
            seen.add(v)
            part.add(v)
            todo.extend(rev[v])
        yield part


def cycle(policy):
    visited = set()
    for x in policy:
        if x in visited:
            continue
        index, path = {}, []
        while x in policy and x not in visited:
            visited.add(x)
            index[x] = len(path)
            path.append(x)
            x = policy[x]
        if x in index:
            return path[index[x]:]
    return []


def certify(g):
    """Find the largest fraction of branching visits on a cycle.
    If the inequality fails, remember the last improving edge.
    Every policy cycle has strictly positive gain (the last update
    on the cycle makes at least one predecessor inequality strict).
    """
    assert g and all(1 <= len(row) <= 2 for row in g.values())
    weight = {u: len(g[u])-1 for u in g}
    witness = cycle({u: g[u][0] for u in g})
    while True:
        rate = Fraction(sum(weight[u] for u in witness), len(witness))
        p, q = rate.numerator, rate.denominator
        pot = dict.fromkeys(g, 0)
        policy = {}
        while True:
            changed = False
            for u, edges in g.items():
                for v in edges:
                    test = q*weight[u]-p+pot[v]
                    if pot[u] < test:
                        pot[u] = test
                        policy[u] = v
                        changed = True
            if not changed:
                return rate, pot, witness
            better = cycle(policy)
            if better:
                assert q*sum(weight[u] for u in better) > p*len(better)
                witness = better
                break


def verify(g, rate, pot, witness):
    # Recheck with the outdegrees read directly from the edge list.
    p, q = rate.numerator, rate.denominator
    for u, edges in g.items():
        assert len(set(edges)) in (1, 2)
        for v in edges:
            assert q*int(len(set(edges)) == 2) <= p+pot[u]-pot[v]
    assert witness and len(set(witness)) == len(witness)
    assert all(v in g[u] for u, v in zip(witness, witness[1:]+witness[:1]))
    assert q*sum(len(set(g[u])) == 2 for u in witness) == p*len(witness)


def max_block(g, steps):
    costs = dict.fromkeys(g, 0)
    for _ in range(steps):
        costs = {u: len(vs)-1+max(costs[v] for v in vs) for u, vs in g.items()}
    return max(costs.values())


def report(tag, g):
    rate, pot, witness = certify(g)
    verify(g, rate, pot, witness)
    best = (max_block(g, 56), max_block(g, 112))
    types = sum(len(e) == 2 for e in g.values())
    print(tag, 'vertices', len(g), 'branching', types, 'rate', rate,
          'potential span', max(pot.values())-min(pot.values()),
          'max over 56,112', *best, 'cycle', ''.join(str(u & 1) for u in witness))


def main():
    data = Path(sys.argv[1]).read_bytes()
    words = {int(w) for w in data.splitlines()}
    assert len(words) == 27847 and max(words) < 2**56
    print('I246 factors', len(words), 'sha256 sorted lines',
          sha256(''.join(str(w)+'\n' for w in sorted(words)).encode()).hexdigest())
    # Controls for the optimiser. One split every two steps, then a split
    # on a self-loop and an acyclic transient leading to that loop.
    for g, expected in [({0:(1,2), 1:(0,), 2:(0,)}, Fraction(1,2)),
                        ({0:(0,1), 1:(0,), 2:(1,)}, Fraction(1,1)),
                        ({0:(1,2), 1:(2,), 2:(2,)}, Fraction(0,1))]:
        r, h, c = certify(g)
        verify(g, r, h, c)
        assert r == expected
    vertices = sorted({w >> 1 for w in words})
    g = {u: tuple(((u << 1) | k) % (1 << 55) for k in range(2)
                  if ((u << 1) | k) in words) for u in vertices}
    assert len(g) == 24898 and all(v in g for e in g.values() for v in e)
    report('whole', g)
    recurrent = []
    for part in components(g):
        if len(part) > 1 or any(u in g[u] for u in part):
            recurrent.append({u: tuple(v for v in g[u] if v in part) for u in sorted(part)})
    print('cyclic components', len(recurrent), 'simple cycles', sum(
        all(len(e) == 1 for e in h.values()) for h in recurrent))
    for h in sorted(recurrent, key=len, reverse=True):
        if any(len(e) > 1 for e in h.values()):
            report('component', h)


if __name__ == '__main__':
    main()
