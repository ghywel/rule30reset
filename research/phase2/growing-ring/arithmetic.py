"""Exact checks for the error from the aggregate and for the transition in first_miss."""
from audit import ring, value, correction

row = [1]
z = []
aggregate = 0
for n in range(1025):
    x = value(row)
    z.append(2*x - 1)
    if n >= 5:
        e = (-1)**n * (3*x + 2*(-2)**n)
        assert e > 0
        assert 60*aggregate == -39*3**(n-5)+8*(-2)**n+15-10*(-1)**n*e
        aggregate = 3*aggregate+correction(row)
    row = ring(row)
print('signed 101 aggregate, ages 5..1024')
count = 0
for h in range(8,1025,8):
    r = (h&-h).bit_length()-1
    scale = 3**h
    for t in range(1025-h):
        e = z[t+h]-scale*z[t]
        low = e & -e
        if t == r:
            assert not e % 2**(r+3)
        else:
            assert low == 2**(min(t,r)+2)
        count += 1
print('first differing bit including early exceptions, all',count,'(t,h) with 8|h, h>0, 0<=t<=1024-h')
