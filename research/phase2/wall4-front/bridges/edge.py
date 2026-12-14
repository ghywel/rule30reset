"""Compare vertical, diagonal and minimal edge scanners. Run python3 -B edge.py."""


def observe(x):
    # West bit first. A=0, C=1, E=2.
    return 2 if x & 1 else (x >> 1) & 1


def traces(k, row):
    """Evolve a 2k-cell bottom interval, its westernmost cell at bit 0."""
    q, d = [], []
    for t in range(k):
        q.append(observe(row >> (k-1)))
        d.append(observe(row >> t))
        row = (row << 1) ^ (row | (row >> 1))
    return tuple(q), tuple(d)


def vertical(q, y):
    return tuple(2 if bit ^ (v != 0) else int(v == 2)
                 for v, bit in zip(q, [int(v == 2) for v in q[1:]] + [y]))


def diagonal(d, y):
    out = []
    for v in reversed(d):
        y ^= v != 0
        out.append(2 if y else int(v == 2))
    return tuple(reversed(out))


def physical(k):
    """Check both entrance descriptions after prepending either bottom bit."""
    projection = {}
    for row in range(1 << (2*k)):
        q, d = traces(k, row)
        assert projection.setdefault(q, d) == d
        for b in (0, 1):
            new = (row << 1) | b
            # H advances one tick and shifts one site east.
            h = new
            for _ in range(k):
                h ^= (h >> 1) | (h >> 2)
            y = h & 1
            assert traces(k, new) == (vertical(q, y), diagonal(d, y))
    return projection


def graph(k, step):
    states = [(0,)*k]
    index = {states[0]: 0}
    edges = []
    for state in states:
        nxt = []
        for y in (0, 1):
            u = step(state, y)
            if u not in index:
                index[u] = len(states)
                states.append(u)
            nxt.append(index[u])
        edges.append(tuple(nxt))
    return states, edges


def refine(edges):
    """Moore refinement. The white state has index 0 and is the sole final state."""
    labels = [0] + [1]*(len(edges)-1)
    rounds = 0
    while True:
        tags = {}
        new = [tags.setdefault((labels[i], labels[a], labels[b]), len(tags))
               for i, (a, b) in enumerate(edges)]
        if new == labels:
            return labels, rounds
        labels = new
        rounds += 1


def completions(d):
    """Top letters produced on 2k successive white bottom inputs."""
    word = 0
    for _ in range(2*len(d)):
        b = 0
        out = []
        for v in d:
            out.append(2 if b else int(v == 2))
            b ^= v != 0
        d = out
        word = 2*word + b
    assert not any(d)
    return word


def check(k):
    ds, de = graph(k, diagonal)
    labels, depth = refine(de)
    assert len(set(labels)) == len(ds)
    assert depth <= 4*k-1
    tails = len(set(map(completions, ds)))
    assert (tails < len(ds)) == (k >= 2)
    vertical_count = '-'
    if k <= 12:
        qs, qe = graph(k, vertical)
        vertical_count = len(qs)
        assert (len(ds) < len(qs)) == (k >= 2)
        # Build the q -> d map by reading the same word from white.
        mapping = {0: 0}
        for i, (a, b) in enumerate(qe):
            for j, v in zip((a, b), de[mapping[i]]):
                assert mapping.setdefault(j, v) == v
        assert set(mapping.values()) == set(range(len(ds)))
        assert all((i == 0) == (v == 0) for i, v in mapping.items())
        classes, q_depth = refine(qe)
        assert q_depth == depth and len(set(classes)) == len(ds)
        assert all(classes[i] == mapping[i] for i in range(len(qs)))
        if k <= 9:
            assert physical(k) == {q: ds[mapping[i]] for i, q in enumerate(qs)}
    print(k, vertical_count, len(ds), tails, depth, flush=True)


if __name__ == '__main__':
    print('k  vertical  diagonal  zero-completions  distinguishing-length')
    for n in range(1, 17):
        check(n)
