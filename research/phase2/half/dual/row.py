"""Independently check the disputed milestone in the opposite bit orientation."""
x, total = 1, 0
m = 212163
for t in range(2*m):
    total += x.bit_count()
    x = (x << 2) ^ ((x << 1) | x)
a = 2*m*(m+1) - total
print('m, B, A, d1, d2', m, x.bit_count(), a, a-2*m, a-x.bit_count())
