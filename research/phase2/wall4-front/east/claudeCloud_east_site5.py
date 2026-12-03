# claudeCloud, K120 (after the runs): inside the trap, what the first six cells read at a kick, and the gap that follows.
# usage: python3 claudeCloud_east_site5.py    (400 easts from a fixed seed; kicks counted from 60 gaps after the last gap other than 3 or 5)
import random
random.seed(11)
def step(y,c,mask): return (((y<<1)|c)^(y|(y>>1)))&mask
tab={}
S=600
for trial in range(400):
    n=2*2*S+80; mask=(1<<n)-1
    y=random.getrandbits(n)
    kicks=[]; states=[]
    for i in range(S):
        kicks.append(y&1); states.append(y & 0xff)
        y=step(y,0,mask); y=step(y,1,mask)
    pos=[i for i,v in enumerate(kicks) if v]
    gaps=[b-a for a,b in zip(pos,pos[1:])]
    # in the trap: after the last gap other than 3 or 5, and 60 gaps later
    odd=[i for i,g in enumerate(gaps) if g not in (3,5)]
    start=(odd[-1]+1 if odd else 0)+60
    for i in range(start,len(gaps)):
        s=states[pos[i]]
        key=((s>>4)&1, gaps[i])        # site 5 at the kick, next gap
        tab[key]=tab.get(key,0)+1
        k2=("sites 1-6", format(s&0x3f,'06b')[::-1], gaps[i])
        tab[k2]=tab.get(k2,0)+1
for k in sorted(tab, key=str): print(k, tab[k])
