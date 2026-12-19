"""Independent cone checks for the two companions and their single flips.

Positions are one-based on the right, age v+1 is the first differing centre.
The two representations use packed rows and a shrinking interval respectively.
"""
from itertools import product

def tick(row):
    return row << 2 ^ (row << 1 | row)

def genesis(r, n):
    return 1 | sum(1 << i for i in range(1, n+1) if i % 3 == r) if r else 1

def packed(n):
    seed = [1]
    for _ in range(n):
        seed.append(tick(seed[-1]))
    ans = []
    for r in range(3):
        x = genesis(r, n)
        # No site farther than n can influence the centre by tick n.
        hits = {}
        for j in range(n+1):
            y = x ^ (1 << j) if j else x
            for t in range(1, n+1):
                y = tick(y)
                if (y ^ seed[t]) >> t & 1:
                    assert j and t >= j and not (seed[t-1] >> (t-1) & 1)
                    hits.setdefault(t-1,j)
                    break
        ans.append(hits)
    return ans

def trace(x, n):
    a = [int(j >= 0 and x >> j & 1) for j in range(-n,n+1)]
    out = [a[n]]
    for _ in range(n):
        a = [l ^ int(z or r) for l,z,r in zip(a, a[1:], a[2:])]
        out.append(a[len(a)//2])
    return out

def control(n=32):
    fast = packed(n)
    ref = trace(1,n)
    for r, found in enumerate(fast):
        x = genesis(r,n)
        assert trace(x,n)==ref
        slow = {}
        for j in range(1,n+1):
            for i,(a,b) in enumerate(zip(ref,trace(x ^ (1<<j),n))):
                if a != b:
                    slow.setdefault(i-1,j)
                    break
        assert slow == found
    for bits in product((0,1),repeat=3):
        x = 1 | sum(b << (i+1) for i,b in enumerate(bits))
        assert (trace(x,3) != ref[:4]) == bool(bits[0] and (bits[1] or bits[2]))
    print('all single edits through 32 matched the independent scalar rule')

if __name__ == '__main__':
    control()
    a,b,c = packed(512)
    print('seed, twin 1, twin 2, union', len(a),len(b),len(c),len(a.keys()|b.keys()|c.keys()))
    for v in sorted((b.keys()|c.keys())-a.keys()):
        print('extra',v,'via',b.get(v),c.get(v))
