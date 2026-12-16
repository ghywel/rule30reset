"""Finite cross-checks, separate from the boundary and clock evaluations."""
from collections import Counter
from cuts import coefficient, decode, near, wedge_residue
from check import weight


def v(x):
    assert x
    return (x & -x).bit_length()-1


def test_cuts():
    coeffs = [coefficient(w)[0] for w in range(129)]
    seed, sums, rows, all_sums = 1, [0]*129, [], []
    for n in range(257):
        rows.append(seed)
        full = (3**n-weight(seed))//2
        for bits in range(17):
            assert near(n, bits)[0] == full % (1 << bits)
        if 0 < n <= 128:
            pairs = decode(sums[n] % (1 << n), n)
            for t, row in enumerate(rows):
                k = 2*t-n
                assert pairs[t] == tuple((row >> j)&1 if j>=0 else 0 for j in (k,k-1))
        all_sums.append([3**n-2*a for a in sums])
        mask = seed & ~(seed << 1) & (seed << 2)
        for w, a in enumerate(sums):
            if w <= n:
                bits = 2*n-w+1
                assert wedge_residue(coeffs[w], n, w, bits) == a % (1 << bits)
            sums[w] = 3*a + weight(mask & -(1 << max(0, 2*n-w+1)))
        seed ^= (seed << 1) | (seed << 2)
    count = 0
    for h in range(1,65):
        d = v(rows[h]-1)
        for n in range(257-h):
            for w in range(129-2*h):
                assert v(all_sums[n+h][w+2*h]-all_sums[n][w]) == d
                count += 1
    print("wedge shifts", count, "pairs through 128, clock and residues through 256 OK")
    for w in (3, 4, 8, 16, 32):
        print("w", w, "coefficient, transient, period", *coefficient(w))
    for n in (2**1024-1, 2**1024, 2**1024+7):
        c, s = near(n, 1536)
        # Independent reductions: all ones for -1, seed for 0, explicit seventh row for 7.
        m = 1 << 1537
        ref = {-1: pow(3, -1, m), 0: 1, 7: weight(rows[7])}
        assert (pow(3, n, m)-2*c-ref[s]) % m == 0
        print("2^1024 %+d" % s, "low 1536 correction bits mod 65536", c % 65536)


def adjacent():
    seen, reverse, sizes = {}, {}, Counter()
    for n in range(1,8):
        seen.clear()
        reverse.clear()
        sizes.clear()
        # Sites -n-1 through n. Each update discards the two outside sites.
        for x in range(1 << (2*n+2)):
            r, digits, total = x, "", 0
            for t in range(n):
                d = ((r >> (n-t)) & 7 == 5) - 2*((r >> (n-t-1)) & 7 == 5)
                digits += {-2:"L", 0:"0", 1:"R"}[d]
                total = 3*total + (-2)**t*d
                r = r ^ ((r >> 1) | (r >> 2))
            normal = digits.replace("0R", "LL")
            assert seen.setdefault(total, normal) == normal
            assert reverse.setdefault(normal,total) == total
            sizes[total,digits] += 1
        largest = max(Counter(k for k, word in sizes).values())
        assert largest <= 2**((n+1)//3)
        print("length", n, "starts", sum(sizes.values()), "words", len(sizes),
              "sums", len(seen), "largest class", largest)


if __name__ == "__main__":
    test_cuts()
    adjacent()
