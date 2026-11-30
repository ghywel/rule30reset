"""Independent S35 two-stage rank replay using a layered automaton of subsets."""
from collections import Counter

import numpy as np


WIDTH = 10
WORDS = 1 << WIDTH


def rows(numbers, width):
    """Columns run from the inner, low bit to the outer, high bit."""
    return (numbers[:, None] >> np.arange(width, dtype=np.uint32) & 1).astype(np.uint8)


def evolve(bits):
    # An output bit uses the outer input as its left Rule 30 argument.
    return bits[:, 2:] ^ (bits[:, 1:-1] | bits[:, :-2])


def make_layers():
    variants = np.arange(4 * WORDS, dtype=np.uint32)
    one_step = evolve(rows(variants, WIDTH + 2)) @ (1 << np.arange(WIDTH))
    maps = [dict(enumerate(segment.tolist())) for segment in one_step.reshape(4, WORDS)]
    states = [tuple(range(WORDS))]
    edges = []
    masses = [1]
    first = [0]
    for tick in range(1, WIDTH + 1):
        targets = {}
        links = np.empty((len(states), 4), dtype=np.int32)
        multiplicity = Counter()
        earliest = []
        for state_id, state in enumerate(states):
            for letter, local in enumerate(maps):
                subset = tuple(sorted({local[x] for x in state}))
                nid = targets.get(subset)
                if nid is None:
                    nid = len(targets)
                    targets[subset] = nid
                    earliest.append(4 * first[state_id] + letter)
                links[state_id, letter] = nid
                multiplicity[nid] += masses[state_id]
        states = list(targets)
        edges.append(links)
        masses = [multiplicity[i] for i in range(len(states))]
        first = earliest
        assert sum(masses) == 4**tick
        print(f"tick {tick:2}: {len(states):6} distinct subsets; "
              f"{sum(masses):7} words; maximum rank {max(map(len, states))}", flush=True)
    return edges, states, masses, first


def drive_states(seeds, edges):
    bits = rows(seeds, 2 * WIDTH)
    node = np.zeros(len(seeds), dtype=np.int32)
    yield node
    for link in edges:
        letter = bits[:, 0] + 2 * bits[:, 1]
        node = link[node, letter]
        yield node
        bits = evolve(bits)


def scores(states, child_cost):
    return [sum(child_cost[x] for x in group) for group in states]


def main():
    edges, states, masses, first = make_layers()
    ranks = np.array([len(group) for group in states])
    remaining = [ranks]
    for link in reversed(edges):
        remaining.append(remaining[-1][link].max(axis=1))
    remaining.reverse()

    inner = np.arange(WORDS, dtype=np.uint32)
    for q, node in enumerate(drive_states(inner, edges)):
        if q > WIDTH // 2:
            break
        print(f"prefix {q}: {max(scores(states, remaining[q][node].tolist()))}", flush=True)

    physical_cost = np.zeros(WORDS, dtype=np.int32)
    for base in range(0, WORDS**2, 32 * WORDS):
        case = np.arange(base, base + 32 * WORDS, dtype=np.uint32)
        for node in drive_states(case, edges):
            pass
        slab = ranks[node].reshape(-1, WORDS)
        physical_cost = np.maximum(physical_cost, slab.max(axis=0))
    totals = scores(states, physical_cost.tolist())
    best = max(totals)
    winners = [i for i, value in enumerate(totals) if value == best]
    print("zero-driver rank:", ranks[0])
    print("physical maximum:", best)
    print("maximizing outer words:", sum(masses[i] for i in winners))
    print("least outer word code:", min(first[i] for i in winners))


if __name__ == "__main__":
    main()
