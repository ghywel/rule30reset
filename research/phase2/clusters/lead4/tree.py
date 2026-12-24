"""Lead 4, bounded clusters: 2-adic prefixes with no two adjacent zeros (one carry cluster) whose G
orbit is odd as far as the prefix decides it. A prefix of n bits decides the parity of G^s for
2s + 1 <= n. Prints the number of such prefixes for odd n."""
import sys
def F(x): return (x >> 1) ^ (x | (x << 1))
def alive(p, n):
    y = p
    for s in range((n - 1) // 2 + 1):
        if y % 2 == 0: return False
        y = F(F(y)) % (1 << max(1, n - 2 * (s + 1)))
    return True
N = int(sys.argv[1]) if len(sys.argv) > 1 else 37
level = [1]
for n in range(2, N + 1):
    nxt = []
    for p in level:
        for c in (0, 1):
            q = p | (c << (n - 1))
            if '00' not in format(q, '0%db' % n) and alive(q, n): nxt.append(q)
    level = nxt
    if n % 2 == 1: print(n, len(level))
