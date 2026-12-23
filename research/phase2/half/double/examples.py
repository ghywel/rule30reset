"""Independent finite checks. Printed seed strings run from west to east."""
import sys
from contextlib import redirect_stdout
from pathlib import Path
import io,runpy

def step(x):
    return x ^ ((x<<1) | (x<<2))

def margins(seed,n):
    x=int(seed,2)
    d=0
    for t in range(n):
        width=len(seed)+2*t
        assert x.bit_length()==width and x%2==1
        m=2*x.bit_count()-width
        d+=m
        yield t,x,m,d
        x=step(x)

for a,b in zip(margins('1',6),margins('11',6)):
    print(a[0],bin(a[1])[2:],bin(b[1])[2:],a[2],b[2],a[3],b[3])
for seed in ('111','1101'):
    n=49184
    for t,_,m,d in margins(seed,n):
        assert (d==0)==(t+1==n)
    area=n*(n+len(seed)-1)
    print(seed,'first accumulated tie at',n,'with',area//2,'of each')
for seed in ('1111110000001','11111100000011','111101001001001','1111010010010011'):
    print(seed,'first five leads',[d for *_,d in margins(seed,5)])

if len(sys.argv)>1:
    # Reuse the original census logic and verify the *entire* recorded report.
    p=Path(__file__).resolve().parent
    result=io.StringIO()
    with redirect_stdout(result):
        state=runpy.run_path(str(p/'count.py'))
    assert result.getvalue()==(p/'count.txt').read_text()
    print('all consecutive balanced heights', [r for r in state['runs'] if len(r)>1])
