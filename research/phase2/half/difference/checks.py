"""Controls, coarse chart comparison and pre-specified checkpoints after the snapshot."""
import math
from pathlib import Path
import subprocess
import numpy as np
from analyse import H, CUT, V, corr, rms

here=Path(__file__).resolve().parent
b=np.loadtxt('blocks.txt',dtype='i8')
w=np.loadtxt('wheels.txt',dtype='i8')
n,d=b[:,:2].T
rows=np.loadtxt('columns.txt',skiprows=1)
for height,lead,centre,largest,where,m2,m4 in rows:
    N=int(height)
    if N>=H:
        assert d[N//H-1]==lead
    if N<=1024:
        count={j:0 for j in range(1-N,N)}
        x={0}
        for t in range(N):
            for j in x:
                count[j]+=1
            x={j for j in range(-t-1,t+2) if (j-1 in x) != (j in x or j+1 in x)}
        C={j:2*v-(N-abs(j)) for j,v in count.items()}
        assert sum(C.values())==lead and C[0]==centre
        assert max(map(abs,C.values()))==abs(C[where])==largest
        assert abs(sum(x*x for x in C.values())/N**2-m2)<1e-10
        assert abs(sum(x**4 for x in C.values())/N**3-m4)<1e-10
print('column totals and direct small controls OK')

ether=['100111110000','111100001001','000010011111']
for i,r in enumerate(ether):
    assert r.count('1')==6
    child=''.join(str(int((r[j-1]=='1') != ('1' in (r[j],r[(j+1)%12])))) for j in range(12))
    assert child==ether[(i+1)%3]
assert set(c.count('1') for c in zip(*ether))=={1,2}
print('period-three control OK')

curve=here.parent/'thirds'/'curve.csv'
t0,d0=np.loadtxt(curve,skiprows=1,usecols=(2,3),delimiter=',').T
coarse=np.interp(n,t0,d0)
e=d-coarse
q=np.diff(e)[:-1]/np.sqrt(np.diff(n*n)[:-1])
print('portable interpolated curve on full grid',rms(coarse-w[:,1]/(64*V[0])),corr(q[:-1],q[1:]))
print('future model peak',[(int(t),int(y),50+50*y/t**2) for t,y in zip(t0,d0) if t==355400817300])

# Use a different implementation of the wheel step to check selected integrals.
log=(here.parent/'thirds'/'wide.log.txt').read_text().splitlines()
resumes=[line.split()[1:] for line in log if line.startswith('resume ')]
def exact(t,p):
    width=int(t)*p//100000
    start=max((rec for rec in resumes if int(rec[0])<width),key=lambda r:int(r[0]))
    result=subprocess.check_output(['./local',*start,str(width)],text=True)
    return int(result.split()[-1])

for k,p in enumerate((75700,75685)):
    z=w[:,1+k]
    assert exact(n[-1],p)==z[-1]
    e=d-z/(64*V[k])
    start=np.searchsorted(n,CUT)
    anchors=e[start:-2]
    delta=np.diff(e[start:-1])
    print('speed',p/100000,'Windows moves toward zero by sign',sum(anchors*delta<0),len(delta),
          'RMS error of carry',rms(delta),'RMS error of reset',rms(e[start+1:-1]))
    for target in (3000000000,3200000000,3500000000,4000000000):
        I=exact(target,p)
        F=I*100000/(64*p)
        print(target,I,'original formula',round(F),'anchored',round(F+e[-1]),
              'reference scale',round(math.sqrt((target**2-int(n[-1])**2)*.15539375)))
