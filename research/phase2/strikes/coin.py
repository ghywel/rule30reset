"""On a uniformly random row a strike is exactly a fair-coin path. Exhaustive check: over all 2^n rows whose cell n is
black (cells 0..n-1 to its left free), the next m choices (left = L, down = D) of the strike each word equally often,
as long as the word cannot read past the known cells."""
from collections import Counter
def words(n, m):
    c = Counter()
    for r in range(1 << n):
        a = [(r >> i) & 1 for i in range(n)] + [1]; x = n; w = ''
        # after a down move the known cells start one further in; m <= n/2 keeps every read inside
        while len(w) < m:
            if a[x-1]: x -= 1; w += 'L'
            else:
                a = [None] + [None if a[i-1] is None or a[i] is None else a[i-1] ^ (a[i] | a[i+1]) for i in range(1, x)] + [1]
                w += 'D'
        c[w] += 1
    return c
for n, m in ((8, 4), (12, 6), (16, 8)):
    c = words(n, m); print(f"{n} free cells, {m} choices: {len(c)} words, counts {set(c.values())}")
