"""Independent small truth tables, naive ranks, collision and article checks."""
from pathlib import Path
import re
from subprocess import check_output
import sys
import numpy as np
if not __debug__: raise SystemExit('enable assertions')
d=Path(__file__).resolve().parent
data=np.memmap(sys.argv[1],'<u4','r').reshape(-1,4)
p=data[:8192,0].astype('i8')
v=np.diff(p)-1
z=np.cumsum(p)[1::2]-2*np.arange(1,len(p)//2+1)**2
def check_rank(N,skip,even,prog):
    args=[prog,str(N),str(skip)]+(['even'] if even else [])
    line=check_output(args,input=data[:N].tobytes()).decode().strip()
    k=int(line.rsplit('=',1)[1])
    s=z[skip//2:N//2] if even else v[skip:N-1]
    num=int.from_bytes(np.packbits(s&1,bitorder='little').tobytes(),'little')
    basis={}
    for i in range(len(s)-k+1):
        row=(num>>i)&((1<<k)-1)
        while row:
            j=row.bit_length()
            if j in basis: row^=basis[j]
            else:
                basis[j]=row
                break
    assert len(basis)==k
    return line
for N,skip in [(32,0),(68,6),(1024,0),(4096,0),(8192,1018)]:
    for even in [False,True]:
        x=check_rank(N,skip,even,sys.argv[2])
        assert check_rank(N,skip,even,sys.argv[3])==x
print('Direct elimination checks all ten rank lower bounds with both multipliers.')
def step(x):return x^((x<<1)|(x<<2))
def simulate(x,t):
    for _ in range(t):x=step(x)
    return x
for t in range(1,129):
    two=2*simulate(1,t).bit_count()
    assert [two-simulate(1+(1<<s),t).bit_count() for s in (2*t-1,2*t,2*t+1)]==[3,2,0]
print('Collision counts 3,2,0 for every t from 1 through 128.')
extra={3:1,5:-1,9:-1,17:1,33:6,65:-6}
s='1'+''.join(format(i,'014b')*(8+extra.get(i,0)) for i in range(1<<14))+'01'
x=int(s,2)
assert len(s)==1835011
for t,expected in enumerate([1,1,1,-3]):
    assert x.bit_length()==len(s)+2*t and 2*x.bit_count()-x.bit_length()==expected
    x=step(x)
print('programmability worked example OK')
x,y,z=1,0,0
hits=[]
for t in range(52):
    if x+y+z==0:hits.append(t)
    if t==50:assert (x,y,z)==(884763262976,-201863462912,-682899800064)
    x,y,z=x+y-3*z,y+z,x
assert hits==[2,4,11,50]
print('skolem worked example OK')
cells=re.findall(r'\| `([01]+)` \| `([01]+)` \| (\d+) \| ([-−+0-9]+) \|',(d/'controls.md').read_text())
assert len(cells)==3
for u,y,b,h in cells:
    assert step(int(u,2))==int(y,2)
    assert y.count('1')==int(b) and 2*(u+y).count('1')-len(u+y)==int(h.replace('−','-'))
print('13-cell examples OK.')
