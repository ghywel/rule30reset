"""One point every 2^22 wheels to 4.3 billion rows, then every 2^28.
Include each late crossing and the three completed excursions' extrema.
"""
import sys
from pathlib import Path

w0=2**38
d={0:0}
with open(sys.argv[1]) as f:
    assert f.readline().strip()=='w,M,I,low,high'
    for row in f:
        a=row.split(',',3)
        w=int(a[0])
        if w%(2**22 if w < 3255100000 else 2**28)==0:d[w]=int(a[2])
assert w==w0
for row in Path(sys.argv[2]).read_text().splitlines():
    a=row.split()
    if a[0] in ('lead','extreme','end') and int(a[1])>2**25:d[int(a[1])]=int(a[-1])
print('w,64I,rows,black_minus_white_rounded')
for w,i in sorted(d.items()):
    print(w,i,(1000*w+756)//757,(1000*i+24224)//48448,sep=',')
