# The loop law. A random state keeps running until it meets its own past. With merging at the exact rate of merge.cpp, c(N) = 1 + p(N) ordered pairs a tick
# (p(N) = p(N-1) + 2 p(N-3), growth kappa = 1.6956), the birthday count gives a mean loop of m(N) sqrt(pi N / 8) 2^N / sqrt(c(N)) ticks, about 2^(0.619 N).
# m(N) averages the shortening when a row comes back shifted by s cells. Nothing is fitted. A random map has mean log2 - log2 mean = -0.685, sd 1.714.
from math import gcd, log, log2, pi, sqrt
L = {13:247, 14:1428, 15:1455, 16:4144, 17:10846, 18:2844, 19:247, 20:3420, 21:597, 22:3256, 23:38249, 24:185040, 25:588425, 26:832, 27:54333, 28:249165, 29:1466066,
     30:1455, 31:2841150, 32:842528, 33:2038476, 34:5656002, 35:18480630, 36:2237472, 37:15260095, 38:9329228, 39:54342483, 40:19211080, 41:51151354, 42:109603410,
     43:1016568418, 44:192218312, 45:1604990340, 46:3688272640}                          # loop met by the first random start, one a size
p = {1: 1, 2: 1, 3: 7}
for n in range(4, 47): p[n] = p[n-1] + 2*p[n-3]
def law(n): return log2(sum(1/gcd(n, s) if s else 1/n for s in range(n))/n*sqrt(pi*n/8)) + n - log2(1 + p[n])/2
OFF = (-1 + (log(2) - 0.5772156649)/2 - log(pi/8)/2)/log(2); SD = sqrt(1 + pi*pi/24)/log(2)
d = [log2(v) - law(n) - OFF for n, v in L.items()]; k = len(d); m = sum(d)/k
xs = [(n, log2(v) - law(n) + (1 - log2(1.695620769559862)/2)*n) for n, v in L.items()]; a = sum(x for x, _ in xs)/k; b = sum(y for _, y in xs)/k; q = sum((x-a)**2 for x, _ in xs)
print("sizes %d to %d: measured minus predicted, mean %.2f (standard error %.2f), sd %.2f (random map %.2f), in powers of two" % (min(L), max(L), m, SD/sqrt(k), sqrt(sum((x-m)**2 for x in d)/k), SD))
print("exponent: measured %.3f +- %.3f, predicted %.4f" % (sum((x-a)*(y-b) for x, y in xs)/q, SD/sqrt(q), 1 - log2(1.695620769559862)/2))
