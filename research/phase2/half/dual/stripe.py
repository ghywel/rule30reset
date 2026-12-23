"""Does 10101 meet the report's second target while shadowing seed 1?"""


def words(x):
    zero = x ^ ((1 << x.bit_length()) - 1)
    zz = (zero >> 1) & (zero >> 2)
    return (zero & zz & (zero >> 3)).bit_count(), (x & zz & (x >> 3)).bit_count()


def step(x):
    return x ^ ((2*x) | (4*x))


x, y = 1, 0b10101
a = d = 0
hits = []
for t in range(49189):
    u, v = words(x)
    assert (u, v) == words(y)
    assert y.bit_length() == x.bit_length()+4
    assert y.bit_count() == x.bit_count()+2
    d += 2*x.bit_count()-x.bit_length()
    if t % 2 == 0:
        if a == y.bit_count():
            hits.append(t//2)
        if t == 49188:
            print('tick, A, B(1), B(10101), common D', t, a, x.bit_count(), y.bit_count(), d)
        a += u-v
    x, y = step(x), step(y)
print('second hits for 10101', hits)
assert hits == [24594]
