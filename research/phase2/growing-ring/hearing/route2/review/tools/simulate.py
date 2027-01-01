# Independent simulation of what the Lean theorems say, with rows built from the printed spatial words (no tables, no places).
import random,time
rng=random.Random(20270101); t0=time.time()
def nxt(r): return [r[i-1]^(r[i]|r[i+1]) for i in range(1,len(r)-1)]
# spatial words read west to east at tick 0; the background's own rows by direct evolution on a ring
W14=[int(c) for c in '1001111110000011000101101100'][::-1]; W40=[int(c) for c in '10010000']
def ring(w):
    rows=[w]
    while True:
        r=rows[-1]; n=len(r); s=[r[i-1]^(r[i]|r[(i+1)%n]) for i in range(n)]
        if s==w: return rows
        rows.append(s)
for name,w,speed,slack in (('14',W14,6,100),('40',W40,2,55)):
    R=ring(w); n=len(w); P=len(R); cell=lambda t,i:R[t%P][i%n]
    # any right side: until the front starts moving west for ever it keeps up with the speed
    worst=None; waits=[]; never=0
    for trial in range(400):
        T=110; L=T+8; E=7*T+40 if speed==6 else 3*T+40; off=rng.randrange(n); d0=0
        row=[cell(0,i+off) for i in range(-L-T,0)]+[1-cell(0,off)]+[rng.randrange(2) for _ in range(E)]; base=-L-T
        fronts=[0]
        for t in range(1,T+1):
            row=nxt(row); base+=1; f=fronts[-1]-1
            while f-base<len(row) and row[f-base]==cell(t,f+off): f+=1
            if f-base>=len(row): break
            fronts.append(f)
        # sweep start: last tick after which every step is -1
        s=len(fronts)-1
        while s>0 and fronts[s]==fronts[s-1]-1: s-=1
        if s<len(fronts)-1: waits.append(s)
        else: never+=1
        for t in range(0,s+1):
            g=speed*t-fronts[t]; worst=g if worst is None else max(worst,g)
    print('background',name,'period',P,'cells',n,'| random right sides: longest wait',max(waits),'not yet swept',never,'| most cells behind the speed before the sweep',worst,'allowed',slack)
    # finite changes
    late=0; bad=0
    for trial in range(1500):
        wd=rng.randrange(1,40); off=rng.randrange(n); T=120; L=2*T+10; ch=[rng.randrange(2) for _ in range(wd)]; ch[0]=1; ch[-1]=1
        row=[cell(0,i+off)^(ch[i] if 0<=i<wd else 0) for i in range(-L,wd+2*T+10)]; base=-L; fr=[0]
        for t in range(1,T+1):
            row=nxt(row); base+=1; f=fr[-1]-1
            while row[f-base]==cell(t,f+off): f+=1
            fr.append(f)
        s=T
        while s>0 and fr[s]==fr[s-1]-1: s-=1
        late=max(late,s); bad+= s>wd-1+slack+1
    print('   finite changes up to 39 cells: latest sweep',late,'beyond the proved deadline',bad,'%.0fs'%(time.time()-t0))
# checkerboard: a change never reaches further west than one cell
bad=0
for trial in range(300):
    row=[1-(i%2) for i in range(-130,0)]+[rng.randrange(2) for _ in range(140)]; base=-130
    for t in range(60):
        row=nxt(row); base+=1; bad+=any(row[i-base]!=1-(i%2) for i in range(base,-1))
print('checkerboard: cells changed west of the proved limit',bad)
