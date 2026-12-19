"""Check the witnesses from scratch, then solve the finite parity equations.

Only the edits in edits.txt are needed. Every retained edit is checked by
evolving the whole diagram without a driver or spatial truncation. Run
python3 recheck.py in this directory. No third-party packages.
"""
from pathlib import Path

def tick(x):
    # Row at t has bit k at coordinate k-t.
    return (x << 2) ^ ((x << 1) | x)

def bit(seed, t, j):
    return seed[t] >> (t+j) & 1 if t+j >= 0 else 0

def verify():
    seed = [1]
    for _ in range(16384):
        seed.append(tick(seed[-1]))
    seen = set()
    single = 0
    for line in Path(__file__).with_name('edits.txt').read_text().splitlines():
        v, r, extra = map(int, line.split())
        assert v not in seen and v < 16384 and 1 <= r <= v+1 and 0 <= extra < 2**32
        # Drop any proposed sites too far to reach the centre.
        alt = (1 | 1 << r | extra << (r+1)) & ((1 << (v+2))-1)
        single += alt.bit_count() == 2
        for t in range(v+1):
            assert not ((alt ^ seed[t]) >> t & 1)
            alt = tick(alt)
        assert (alt ^ seed[v+1]) >> (v+1) & 1
        assert bit(seed, v, 0) == 0
        seen.add(v)
    print('verified', len(seen), 'dates including', single, 'from single flips')
    return seed, seen

def observations(seed, seen, depth, start):
    ans = []
    for v in sorted(seen):
        if v < max(start, depth-1):
            continue
        a = bit(seed, v, 1)
        key = tuple(a ^ bit(seed, v+1-d, -d) for d in range(1, depth+1))
        ans.append((v, key, a))
    return ans

def impossible(data, p):
    # Distinct vertex types for the residue and normalized record.
    graph = {}
    for t, k, a in data:
        graph.setdefault(t%p, []).append((k, a))
        graph.setdefault(k, []).append((t%p, a))
    val = {}
    for root in graph:
        if root in val:
            continue
        val[root] = 0
        queue = [root]
        for i in queue:
            for j, a in graph[i]:
                b = val[i] ^ a
                if j in val:
                    if val[j] != b:
                        return True
                else:
                    val[j] = b
                    queue.append(j)
    assert all(val[t%p] ^ val[k] == a for t,k,a in data)
    return False

def pair_only(data, p):
    # Weaker baseline: look only for two opposite labels on one edge.
    seen = {}
    return any(seen.setdefault((t%p,k), a) != a for t,k,a in data)

def through(test, data):
    for p in range(1, 16385):
        if not test(data, p):
            return p-1
    raise AssertionError('no period can be ruled out at 16384 distinct phases')

def main():
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    seed, seen = verify()
    four = observations(seed, {7,17,32,43}, 5, 7)
    assert {t for t,_,_ in four} <= seen
    assert impossible(four, 3) and not pair_only(four, 3)
    for t,k,a in four:
        print(t, 'phase', t%3, 'record', str(a)+''.join(str(a^b) for b in k))
    print('D start compulsory_examples pair_through parity_through')
    for d in [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20]:
        for start in [d-1,4096,8192]:
            table = observations(seed, seen, d, start)
            print(d, start, len(table), through(pair_only,table), through(impossible,table))

if __name__ == '__main__':
    main()
