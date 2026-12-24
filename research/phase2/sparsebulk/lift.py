from seam import force
from pathlib import Path
for row in Path('clocks.txt').read_text().splitlines():
    if 'open at' not in row:continue
    _,p,n,x,*_=row.split()
    n,x=int(n),int(x)
    print('clock/span',p,n,flush=True)
    wmax=0
    for j in range(n):
        w,L=force(n,x,j,26)
        if not w:
            print('first open',j,'levels',L,flush=True)
            break
        if w>wmax:
            print('width record',j,w,flush=True)
            wmax=w
    else:print('all forced',wmax,flush=True)
