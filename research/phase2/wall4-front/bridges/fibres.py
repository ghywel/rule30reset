"""White continuation. Distinct physical parent states per half and full image."""
from collections import defaultdict
from itertools import product
from states import advance, state


def half(h, q):
    j = [0]
    for bit in q:
        j.append(j[-1] ^ bit)
    return tuple(j + [0]), tuple(a | b for a, b in zip(h, j))


def candidates(j, u):
    return [s for s in range(2, len(j) - 3)
            if j[s-1:s+3] == (0, 1, 0, 1) and u[s-1] == u[s+1] == 1]


def verify(group, j, u, n):
    slots = candidates(j, u)
    assert all(b-a == 2 or b-a >= 4 for a, b in zip(slots, slots[1:]))
    assert len({q for h, q in group}) == 1
    assert len({tuple(x for i, x in enumerate(h) if i not in slots)
                for h, q in group}) == 1
    for h, q in group:
        for i in slots:
            if i-2 in slots and i+2 in slots:
                assert h[i-2:i+3:2] != (1, 0, 1)
    # Number of binary words avoiding 101 by a suffix automaton.
    bound = 1
    cost = 0
    for i in slots:
        if i-2 not in slots:
            a, b, c = 1, 0, 0
            cost += 1
        a, b, c = a+c, a+b, b
        cost += 1
        if i+2 not in slots:
            bound *= a+b+c
    assert cost <= n
    assert len(group) <= bound
    return bound


def main():
    print("n, histories passing, parents, halves, full images, max parents per half/full, max slot bound")
    first = None
    for n in range(13):
        parents = {}
        halves, full = defaultdict(set), defaultdict(set)
        passed = 0
        for w in product((0, 1), repeat=n):
            h, q = state(w)
            if h[0]:
                continue
            passed += 1
            parents[h, q] = w
            j, u = half(h, q)
            b = j[-2]
            assert state(w + (b,)) == advance((h, q), b)
            halves[j, u].add((h, q))
            full[advance((h, q), b)].add((h, q))
        largest = 0
        for (j, u), group in halves.items():
            largest = max(largest, verify(group, j, u, n))
            if not first and len(group) > 1:
                first = (n, sorted("".join(map(str, parents[p])) for p in group),
                         candidates(j, u))
        print(n, passed, len(parents), len(halves), len(full),
              max(map(len, halves.values()), default=0),
              max(map(len, full.values()), default=0), largest)
    print("First half-step merger (sample histories and slots):", first)


if __name__ == "__main__":
    main()
