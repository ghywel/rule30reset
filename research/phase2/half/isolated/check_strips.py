"""Exact strip bound checker. State bit i is site i-c, west to east."""
from fractions import Fraction
import json
from pathlib import Path


def edges(w):
    n = 1 << w
    for x in range(n):
        for left in (0, 1):
            for right in (0, 1):
                z = x | (right << w)
                yield x, (((z << 1) | left) ^ (z | (z >> 1))) % n


def check(c, v, cycles):
    w = len(v) - 1
    n = 1 << w
    E = list(edges(w))
    f = [v[0] + sum(a * ((x >> j) & 1) for j, a in enumerate(v[1:])) for x in range(n)]
    # Each feasible transfer obeys f(x) <= V(y)-V(x).
    V = [0]*n
    for _ in range(n):
        u = V.copy()
        for x,y in E:
            V[y] = max(V[y], u[x] + f[x])
        if V == u:
            break
    assert all(V[y] >= V[x] + f[x] for x,y in E)
    bound = Fraction(v[c+1] - sum(v) - v[0], 2*v[c+1])
    # Weighted cycle multisets certify optimality for the relaxed finite graph.
    counts = [0]*w
    total = 0
    E = set(E)
    for mass, vertices in cycles:
        assert mass > 0 and vertices
        for x,y in zip(vertices, vertices[1:]+vertices[:1]):
            assert (x,y) in E
            total += mass
            for j in range(w):
                counts[j] += mass*((x >> j) & 1)
    for j, count in enumerate(counts):
        assert Fraction(count,total) == (bound if j == c else Fraction(1,2))
    print(f'[{(-c):+d},{(w-1-c):+d}] p0', '<=' if v[c+1] > 0 else '>=', bound,
          'span', max(V)-min(V), 'cycles', len(cycles), 'mass', total)


if __name__ == '__main__':
    for instance in json.loads(Path(__file__).with_name('strips.json').read_text()):
        check(*instance)

    # Recheck the supplied four inequalities independently of the optimal flows.
    for v in ([-2,1,2,0], [0,3,2,-10,-2,0], [-9,1,1,4,7,2,0,0],
              [0,0,1,1,-6,-2,2,0]):
        w=len(v)-1
        V=[0]*(1<<w)
        for _ in range(1<<w):
            u=V.copy()
            for x,y in edges(w):
                V[y]=max(V[y],u[x]+v[0]+sum(a*(x>>i&1) for i,a in enumerate(v[1:])))
            if u==V: break
        assert u==V
        print('supplied',v,'verified span',max(V)-min(V))
