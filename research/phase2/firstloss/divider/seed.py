"""Single-seed closing whites. Index t is row phase mod 2P. See README for inputs."""
from pulses import show,dry
# Short prefix by direct simulation, a multiple of all the small clocks.
r=1
small=[]
for t in range(2048+16):
    if t>=2048:small.append(r)
    r=((r<<2)^(r|(r<<1)))&((1<<401)-1)
def wheel(j,p):
    assert all(((x>>(j+1))&1)==0 for x in small)
    assert all(((small[t]^small[t%p])>>j)&1==0 for t in range(16))
    return sum(((v>>j)&1)<<t for t,v in enumerate(small[:p]))
inputs=[(2,7,wheel(6,2)),(7,28,wheel(27,4)),(28,399,wheel(398,8)),
    (399,53207,0x28c3),(87866,1420878968,0xdae372fa)]
assert show(inputs[2][2],8)=='00001011'
for e,(a,b,q) in enumerate(inputs):
    p=1<<e
    u=show(q,2*p)
    E=q^(q>>p)
    assert E% (1<<p)
    def read(q,i,n,p):
        return sum(((q>>((i+t)%p))&1)<<t for t in range(n))
    def actual(i):
        for n in range(1,min(100,(b-a)//2)+1):
            if not all(dry(read(q,i+j,n,2*p),n) for j in (0,p)):return n
    def projected(i):
        live=[0]
        for n in range(1,min(18,(b-a)//2)+1):
            z=read(E,i,n,p)
            live=[v for w in live for v in (w,w+(1<<(n-1))) if dry(v,n) and dry(v^z,n)]
            if not live:return n
    direct=list(map(actual,range(p)))
    mask=list(map(projected,range(p)))
    assert all(n is None or x<=n for x,n in zip(direct,mask))
    print(a,b,'q',u,'pulse',show(E%(1<<p),p),'odd',u.count('1')%2)
    print('direct',direct,'mask',mask,'fired',sum(z is not None for z in mask))
