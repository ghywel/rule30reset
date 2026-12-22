"""Evaluate the fair-walk last-tie formula at the observed endpoint. No fit to Rule 30."""
from math import fsum,pi,asin,sqrt
n=12583168//2
r=195112//2
u=1.0
for i in range(1,n+1):
    u*=1-1/(2*i)


def terms():
    # a_j = u_j u_(n-j), a_0 = u_n.
    a=u
    yield a
    for j in range(r):
        a*=((2*j+1)/(2*j+2))*((2*(n-j))/(2*(n-j)-1))
        yield a


print('Fair walk, endpoint',2*n,'cut',2*r)
print(f'Tie at endpoint {u:.10f}')
print(f'Last tie at or before cut, finite sum {fsum(terms()):.10f}')
print(f'Last tie at or before cut, arcsine approximation {2/pi*asin(sqrt(r/n)):.10f}')
