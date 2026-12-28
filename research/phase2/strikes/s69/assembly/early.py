# the single-run clusters of the seed for P = 8: do they fork before the settled row? And settled starts east of the wall.
T=4300; rows=[1]
for t in range(T): r=rows[-1]; rows.append((r<<2)^((r<<1)|r))
c=lambda t,z:(rows[t]>>(z+t))&1 if -t<=z<=t else 0
def nx(p): t,z=p; return (t,z-1) if c(t,z-1) else (t+1,z)
P,u,J,far=8,1200,399,3600
memo={}
def name(p):
    path=[]
    while p not in memo and p[0]-p[1]<far: path.append(p); p=nx(p)
    n=memo.get(p,p)
    for q in path: memo[q]=n
    return n
st=lambda t,z:c(t,z) and not c(t,z-1)
birth=lambda t,z:c(t,z-2) and c(t,z-1) and not c(t,z) and not c(t,z+1) and not c(t,z+2)
runs={}
for t in range(u,u+P):
    for z in range(-t,J-t):
        if st(t,z): runs.setdefault(name((t,z)),{}).setdefault(t,[]).append(z)
one=[n for n,d in runs.items() if all(len(v)==1 for v in d.values())]
print('clusters',len(runs),'one run per row in rows 1200-1207:',len(one))
for n in one:
    last=0; nb=0
    for t in range(0,u):
        k=[z for z in range(-t,t+1) if st(t,z) and name((t,z))==n]
        if len(k)>1: last=t; print('  row',t,'runs start at',k)
        nb+=sum(1 for z in range(-t-1,t+2) if birth(t,z) and name((t+1,z))==n)
    print('cluster',one.index(n),'births below row 1200:',nb,'last row with two runs:',last or None)
def settled(t,z):
    p=(t,z)
    for _ in range(2*P): p=nx(p)
    return p==(t+P,z-P)
S=[z for z in range(-u,u+1) if st(u,z) and settled(u,z)]
print('settled starts in row 1200: west',sum(u+z<J for z in S),'east',sum(u+z>=J for z in S))
