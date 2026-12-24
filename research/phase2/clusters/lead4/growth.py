"""Lead 4, clusters along a trajectory: the least number of carry clusters popcount(K(F^t x)) at age t,
over the starts x = 1 .. 2047 and 100 random odd 200-bit starts (seed 1)."""
import random
def F(x): return (x >> 1) ^ (x | (x << 1))
def K(x): return x ^ (x & ((x >> 1) | (x >> 2)))
random.seed(1)
ages = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]
low = {a: 10 ** 9 for a in ages}
for x in list(range(1, 2048)) + [random.getrandbits(200) | 1 for _ in range(100)]:
    y = x
    for t in range(ages[-1] + 1):
        if t in low: low[t] = min(low[t], bin(K(y)).count('1'))
        y = F(y)
print("age, least cluster count:", [(a, low[a]) for a in ages])
