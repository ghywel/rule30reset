"""R222. Complete mask histories read from the right edge, one depth at a time."""
from collections import deque

CAP = 500000


def test(n):
    m = (1 << n) - 1
    def choices(a, b):
        # Current column = new initial bit XOR cumulative OR of the last two columns.
        x = (a | b) << 1
        shift = 1
        while shift < n:
            x ^= x << shift
            shift *= 2
        x &= m
        for c in (x, x ^ m):
            yield c, c & ~b & a

    # The graph includes the common states before first divergence.
    start = (0, 0, 0, 0)
    q, parent, edges = deque([start]), {start: None}, {}
    def path(s):
        a, b = '', ''
        while s != start:
            a += str(s[1] & 1)
            b += str(s[3] & 1)
            s = parent[s]
        return a or '0', b or '0'

    while q:
        if len(parent) > CAP:
            print(n, 'state cap', CAP, flush=True)
            return False
        s = q.popleft()
        a,b,u,v = s
        same = a == u and b == v
        if not same:
            edges[s] = []
        for c, mark in choices(a,b):
            for w, mark2 in choices(u,v):
                if mark != mark2 or (same and (c & 1) > (w & 1)):
                    continue
                t = (b,c,v,w)
                if not same:
                    if b == v and c == w:
                        aa, bb = path(s)
                        rows = int(str(c & 1) + aa, 2), int(str(w & 1) + bb, 2)
                        first, second = rows
                        assert first != second
                        for _ in range(n):
                            mask = lambda x: x & ~(x << 1) & (x << 2)
                            step = lambda x: x ^ ((x << 1) | (x << 2))
                            assert mask(first) == mask(second)
                            first, second = step(first), step(second)
                        print(n, 'same masks', *rows, 'states seen', len(parent), flush=True)
                        return False
                    edges[s].append(t)
                if t not in parent:
                    parent[t] = s
                    q.append(t)

    # No return to the diagonal. A cycle would allow an infinite western continuation.
    indeg = dict.fromkeys(edges, 0)
    for ts in edges.values():
        for t in ts:
            indeg[t] += 1
    q = deque(s for s in edges if not indeg[s])
    length = dict.fromkeys(edges, 1)
    cnt = 0
    while q:
        s = q.popleft()
        cnt += 1
        for t in edges[s]:
            length[t] = max(length[t], length[s] + 1)
            indeg[t] -= 1
            if not indeg[t]:
                q.append(t)
    print(n, 'finite rows separated, common states',len(parent)-len(edges),
          'distinct',len(edges), 'cyclic remainder',len(edges)-cnt,
          'max acyclic depth',max(length.values(), default=0), flush=True)
    return cnt == len(edges)


if __name__ == '__main__':
    for i in range(1, 13):
        if test(i):
            break
