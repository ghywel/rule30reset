"""Independent finite checks of the local continuation bound. Python 3.9+, assertions on."""
from itertools import product


def check_graphs():
    # All recurrent factor graphs on binary blocks through length three.
    for r in (2, 3):
        v = 1 << r
        edges = [(i // 2, i % v) for i in range(2*v)]
        count = checked = 0
        for mask in range(1, 1 << (2*v)):
            nodes = set()
            adj = [set() for _ in range(v)]
            for i, (a, b) in enumerate(edges):
                if (mask >> i) & 1:
                    nodes.update((a,b))
                    adj[a].add(b)
            if any(not adj[a] for a in nodes) or all(len(adj[a]) == 1 for a in nodes):
                continue
            def reaches(a):
                s = {a}
                while True:
                    t = s.union(*(adj[b] for b in s))
                    if t == s:
                        return s
                    s = t
            if any(reaches(a) != nodes for a in nodes):
                continue
            count += 1

            # Check each directed simple cycle separately. The maximum mean
            # density of a marker is attained on one of them.
            def cycles(path):
                for j in adj[path[-1]]:
                    if j == path[0]:
                        yield path
                    elif j>path[0] and j not in path:
                        yield from cycles(path + [j])
            for a in nodes:
                for cyc in cycles([a]):
                    for n in range(1,r):
                        for u in {x >> n for x in cyc}:
                            k = sum((x >> n) == u for x in cyc)
                            f = sum((x >> n) == u for x in nodes)
                            assert f*len(cyc) > n*k
                            checked += 1
        print('Binary length',r,'graphs',count,'cycle-marker tests',checked)


def check_remainders():
    # Independent direct cycle test. Every choice of exit position is
    # covered, since rotations are read separately. Equality of an entire
    # period implies uniqueness of the next letter. Thus for L≥d the
    # ambiguous suffix case disappears.
    words = markers = 0
    for d in range(1,15):
        for b in product('01',repeat=d):
            w = ''.join(b)
            if w in (w+w)[1:-1]:
                continue
            words += 1
            z = w * 4
            end = d*3
            longest = 0
            for h in range(1,d):
                if z[end-h] == z[end]:
                    continue
                l = 0
                while z[end-l-1] == z[end-l-1-h]:
                    l += 1
                longest = max(longest,l)
            for L in range(1,d+1):
                groups = {}
                for i in range(d):
                    u = z[end-i-L:end-i]
                    groups.setdefault(u,[]).append(i)
                for I in groups.values():
                    markers += 1
                    # For each r=0,...,d-1, test f(r)<a. It suffices to
                    # check just at ones i and the right endpoint d−1.
                    k = len(I)
                    a = sum(L+i>longest for i in I)
                    for b,i in enumerate(I):
                        assert k*i - d*b < d*a
                    assert a>=1
    print('Binary primitive cycles through 14',words,'oriented markers',markers)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    check_graphs()
    check_remainders()
