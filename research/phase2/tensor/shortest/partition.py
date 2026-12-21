"""Check H(1)..H(20) with Python 3, without -O or external packages.

The .txt records a full binary tree. It was refined from a partition by
Harry Wade on Rule30PrizeKit PR #774. The .rup contains a trimmed CaDiCaL
LRAT proof with no deletion lines and no terminating zeros after hints.
Both are checked from scratch. Bit 0 in every witness means site +1.
"""

from pathlib import Path
from functools import lru_cache

EAST = [
    0x9a7e53b9e5ef98468ada1abe25190bc5,
    0x21569b43c0abfdd0bc5,               # #746, lowerSeven
    0xbbccc534740ce321fcfe2f2d1feceda5,
    0x66c4d397c0570fe7a13927b59f6ceda5,
    0x84184c715baa8e55612738bd1f6ceda5,
    0x66c4d397d0570fe7a1392fb51f6ceda5,  # #747, #774 sharpConstant
    0x63207fa11e0008dc4baa4e475d8fedd1f6ceda5,
    0x20b2eaa2b53ee5533d78430d9e218fedd1f6ceda5,
    # Additional #774 witnesses from commit 8ceea82, ordered by number of pairs.
    0xb1310245,
    0x24d97a045,
    0x46aa78a45,
    0xcce87feaae4ad3d0d0783c9b77ee8a1b0f0c7bff901374dd4b598634794c9e93,
    0x5b675efd57a9256d4297cc51cbb7cd4a5c8f42aed9fde978e2f6ed0868a06045,
    0x3fea3d027fc69a53c063f1fdcf80234e8b1e10a32142041fd2b6646cd9ab5145,
    0x8e8b82926ebb01a5735d98b57bfa9efa0c79f2fddd06ed6e64e6b0b790e66cf3,
]


def step(x):
    """Bit 0 is site +1. Site 0 is always black."""
    return ((x << 1) | 1) ^ (x | (x >> 1))


def partition():
    """Read a full binary tree in preorder. 0 = leaf, 1 = both children."""
    bits = iter(Path(__file__).with_suffix('.txt').read_text().split())
    bits = iter(''.join(bits))
    leaves = []

    def read(n, x):
        token = next(bits)
        if token == '0':
            assert n >= 2
            leaves.append((n, x))
            return len(leaves) - 1
        assert token == '1'
        return read(n+1, x), read(n+1, x | (1 << n))

    root = read(0, 0)
    assert next(bits, None) is None
    return root, leaves


def compatible(branch, n, x):
    """Return every leaf compatible with n known low bits."""
    while n and not isinstance(branch, int):
        branch = branch[x & 1]
        x >>= 1
        n -= 1
    if isinstance(branch, int):
        return [branch]
    return compatible(branch[0], 0, 0) + compatible(branch[1], 0, 0)


def upper(stop):
    root, leaves = partition()
    assert len(leaves) == 101275 and max(n for n, _ in leaves) == 74
    edges = []
    for n, x in leaves:
        if (x & 3) == 2:
            # The leading 01 is now permanent. Erase it at no tick cost.
            edges.append(compatible(root, n - 2, x >> 2))
        else:
            # A tick fixes n-1 outputs. If the last input is black,
            # its OR ignores the unknown next cell and fixes one more.
            edges.append(compatible(root, n - 1 + (x >> (n-1)), step(x)))

    # A cycle of tick edges would prevent this recursion from completing.
    previous = [0] * len(leaves)
    delays = [previous]
    for k in range(1, stop+1):
        @lru_cache(None)
        def worst(i):
            if (leaves[i][1] & 3) == 2:
                return max(previous[j] for j in edges[i])
            return 1 + max(worst(j) for j in edges[i])

        previous = [worst(i) for i in range(len(leaves))]
        worst.cache_clear()
        if k <= 19:
            delays.append(previous)
        h = max(previous)
        if k == 19:
            assert h == 162
            refute(critical(leaves, edges, delays))
            h -= 1
            delays.clear()
        yield h


def critical(leaves, edges, delays):
    """Any history attaining 162 must follow maximizing edges at every step."""
    rows = {t: set() for t in range(0, 61, 2)}
    todo = [(19,i) for i,d in enumerate(delays[19]) if d == 162]
    seen = set()
    while todo:
        k, i = todo.pop()
        if (k,i) in seen:
            continue
        seen.add((k,i))
        d = delays[k][i]
        t = 162-d
        if t > 60:
            continue
        n, x = leaves[i]
        cost = int((x & 3) != 2)
        if cost and t in rows:
            # Restore previously removed pairs, then truncate conservatively.
            bits = '01' * (19-k) + format(x, f'0{n}b')[::-1]
            rows[t].add(bits[:min(130-t, 88)])
        q = k-1+cost
        for j in edges[i]:
            if d == cost+delays[q][j]:
                todo.append((q,j))
    return rows


def clauses(rows):
    """Boolean constraints on sites 0..130-t for t = 0..60."""
    def v(t, i):
        return 1 + 257*t + i

    for t in range(60):
        yield [v(t,0)]  # black drive
        for i in range(1, 130-t):
            l, c, r, y = v(t,i-1), v(t,i), v(t,i+1), v(t+1,i)
            # If c or r, then y differs from l. Otherwise y equals l.
            for a, b in [(l,y), (-l,-y)]:
                yield [a,b,-c]
                yield [a,b,-r]
                yield [a,-b,c,r]

    def restrict(t, opts, ban):
        # Each missing branch forbids the prefix leading to that branch.
        if not opts:
            yield ban
        elif '' not in opts:
            p = v(t, 1+len(ban))
            for b, lit in [('0',p), ('1',-p)]:
                yield from restrict(t, [w[1:] for w in opts if w[0]==b],
                                    ban+[lit])

    for t in sorted(rows):
        yield from restrict(t, rows[t], [])


def refute(rows):
    """Prove the empty clause by reverse unit propagation, checking all hints."""
    db = dict(enumerate(clauses(rows), 1))
    count = 0
    for line in Path(__file__).with_suffix('.rup').read_text().splitlines():
        key, *data = map(int, line.split())
        end = data.index(0)
        clause = data[:end]
        assert key not in db
        # Assume the new clause false. Every hint must give a forced literal
        # until one already-proved clause has no remaining possible literal.
        false = set(clause)
        for hint in data[end+1:]:
            remaining = set(db[hint]) - false
            if not remaining:
                break
            assert len(remaining) == 1
            false.add(-remaining.pop())
        else:
            raise AssertionError(('no conflict', key))
        db[key] = clause
        count += 1
    assert not db[key]
    assert count == 2612 and len(rows[60]) == 38


def lower(k, limit):
    """Direct simulation, retaining every pair. Verify the first lock."""
    mask = (1 << (2*k)) - 1
    striped = 2 * (mask // 3)
    for x in EAST:
        y = x
        for _ in range(limit-1):
            y = step(y)
        assert step(y) & mask == striped
        if y & mask != striped:
            return x
    raise AssertionError(('No lower witness', k, limit))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    for k, h in enumerate(upper(20), 1):
        print(k, h, hex(lower(k, h)))
