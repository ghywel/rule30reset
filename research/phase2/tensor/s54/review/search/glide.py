# Ether domain walls in plain Rule 30 on a ring: ether(shift s1)^a, junk j, ether(shift s2)^b, then evolve and see whether the
# disturbed region stays bounded (a glider) or grows.
import itertools, random
E=[0,1,0,0,1,1,0]
def step(r):
    n=len(r); return [r[i-1]^(r[i]|r[(i+1)%n]) for i in range(n)]
# ether: check the plain ring of period 7 is periodic in time and get its rows
r=E*20; rows=[r]
for t in range(8): rows.append(step(rows[-1]))
for t in range(1,9):
    for s in range(7):
        if rows[t]==(E*20)[s:]+(E*20)[:s]: print('ether row at tick',t,'is the shift by',s)
def ether_mask(r,t):
    # cells consistent with SOME ether phase locally: mark cell i good if the window i-6..i+7 equals some shifted ether window
    n=len(r); W=[tuple((E*3)[s:s+14]) for s in range(7)]; good=[0]*n
    for i in range(n):
        w=tuple(r[(i+k)%n] for k in range(14))
        if w in W:
            for k in range(14): good[(i+k)%n]=1
    return good
random.seed(1); res={}
n=7*120
for s2 in range(7):
  for jl in range(0,7):
    for trial in range(40 if jl else 1):
        junk=[random.getrandbits(1) for _ in range(jl)]
        r=E*40+junk+(E*80)[s2:]; r=(r+E*200)[:n]
        for t in range(400): r=step(r)
        g=ether_mask(r,400); bad=n-sum(g)
        res.setdefault((s2,jl),[]).append(bad)
for k,v in sorted(res.items()): print('shift',k[0],'junk',k[1],'disturbed cells after 400 ticks: min',min(v),'max',max(v))
