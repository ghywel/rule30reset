"""Independent replay of the statements in README.md, straight from the picture: a row between two black cells, one
update of Rule 30, one new cell at the far (left) end. Nothing here is shared with the Lean files or the C++ searches."""
import random
random.seed(20261231)
def grow(x,v):
    r=[1]+x+[1]
    return [v]+[r[i-1]^(r[i]|r[i+1]) for i in range(1,len(x)+1)]
word=lambda s:[int(c) for c in s]
rnd=lambda n:[random.getrandbits(1) for _ in range(n)]

# 1. the crystal
x=word('010111011101100'); tip='010000110000101101111100110110011000'; y=x[:]; rows=[]
for t in range(4000):
    assert y[-1]==int(tip[t%36]); rows.append(y); y=grow(y,int(t%3==0))
new=[rows[t+36][:36] for t in range(0,3900,36)]
assert all(rows[t+36][36:]==rows[t] for t in range(3900)) and all(n==new[0] for n in new)
print('1. additions 100100...: last cell repeats 111 times; every 36 ticks the row gains the same 36 cells in front:',''.join(map(str,new[0])))

# 2. every added cell black = Rule 30 from a finite start in white, with a black wall at the right
for _ in range(300):
    x=rnd(random.randint(1,12)); y=x[:]; full=[0]*70+[1]+x+[1]
    for t in range(60):
        y=grow(y,1); full=[0]+[full[i-1]^(full[i]|full[i+1]) for i in range(1,len(full)-1)]+[1]
        k=len(y); assert full[-1-k:-1]==y and full[-2-k]==1 and not any(full[:-2-k])
print('2. all additions black is the pyramid with a wall beside it: 300 starts, 60 ticks')

# 3. the ring: added cell = opposite of the last cell = one update round the circle with a black cell in the gap
for _ in range(300):
    y=rnd(random.randint(1,12))
    for t in range(40):
        c=[1]+y; m=len(c); z=[c[i-1]^(c[i]|c[(i+1)%m]) for i in range(m)]
        y2=grow(y,1-y[-1]); assert z==y2; y=y2
print('3. additions opposite to the last cell are the West ring: 300 starts, 40 ticks')

# 4. when an added cell is heard; and the additions read back from the last cell alone
for _ in range(400):
    n=random.randint(1,9); T=60; t0=random.randrange(12); x=rnd(n); a=rnd(T); b=a[:t0]+[1-a[t0]]+rnd(T-t0-1); s=[];u=x[:];w=x[:];s2=[]
    for t in range(T): s.append(u[-1]); s2.append(w[-1]); u=grow(u,a[t]); w=grow(w,b[t])
    first=next(i for i in range(T) if s[i]!=s2[i]); assert first==n+2*t0+1
    # columns from the last cell: W0=s, W1(t)=not s(t+1), W[j+2](t)=W[j+1](t+1) xor (W[j+1](t) or W[j](t))
    W=[s,[1-s[t+1] for t in range(T-1)]]
    while len(W[-1])>1: p,q=W[-2],W[-1]; W.append([q[t+1]^(q[t]|p[t]) for t in range(len(q)-1)])
    assert [W[j][0] for j in range(n)]==x[::-1]
    for t in range((T-n-3)//2): assert W[n+t][t]==1 and W[n+t+1][t]==1-a[t]
print('4. an added cell is first heard n+2t+1 ticks in; start and additions read back from the last cell: 400 pairs')

# 5. the two-tick additions never settle (first repeats looked for up to 40 ticks, on 400 ticks), all starts to 6 cells
def settles(x,f,T=400,P=40):
    y=x[:]; s=[]
    for t in range(T): s.append(y[-1]); y=grow(y,f(t,y))
    return any(all(s[i]==s[i+p] for i in range(T//2,T-p)) for p in range(1,P+1))
for n in range(1,7):
    for v in range(2**n):
        x=[v>>i&1 for i in range(n)]
        for w in ([0],[1],[0,1],[1,0]): assert not settles(x,lambda t,y:w[t%len(w)],200)
assert settles(word('010111011101100'),lambda t,y:int(t%3==0))
print('5. additions of period one or two: no start of up to 6 cells settles; the crystal does (control)')

# 6. every period below 36: one word of additions, letter by letter, from the two conditions on the lanes.
#    d = opposite of the added cell; lane 0 is black, lane 1 is d; lane p must be black and lane p+1 must be d, p later.
def survivors(p,depth):
    out=[]; L=[[] for _ in range(p+2)]
    def go(n):
        if n==depth: out.append(''.join(map(str,L[1]))); return
        for e in (0,1):
            size=[len(r) for r in L]; L[1].append(e); L[0].append(1); ok=True
            for k in range(2,p+2):
                while len(L[k])+1<len(L[k-2]) and len(L[k])<len(L[k-1]):
                    s=len(L[k]); L[k].append(L[k-2][s+1]^(L[k-2][s]|L[k-1][s]))
            ok=all(L[p][size[p]:]) and (n<p or len(L[p+1])<=n-p or L[p+1][n-p]==e)
            if ok: go(n+1)
            for k,r in enumerate(L): del r[size[k]:]
    go(0); return out
import sys; sys.setrecursionlimit(10000)
left={p:survivors(p,150) for p in range(2,22)}
print('6. periods 2 to 21, words of additions alive after 150 letters:',{p:sorted(set(w[-8:] for w in v)) for p,v in left.items() if v})
assert set(left)-{p for p in left if left[p]}==set(range(2,22))-{14}

# 7. the one survivor (28 cells wide, 14 or 28 ticks): no black column fits on its right
def rule(a,b,c): return a^(b|c)
def tree(p):
    L=[[1]*4,[0,1,1,1]]
    while len(L)<30: a,c=L[-2],L[-1]; L.append([a[(t+1)%4]^(a[t]|c[t]) for t in range(4)])
    assert L[28:]==L[:2]
    Q=[tuple(L[(j-t)%28][t%4] for t in range(p)) for j in range(28)]
    start={(Q[j],Q[(j+1)%28]) for j in range(28)}; seen=set(start); todo=list(start); walls=0
    while todo:
        u,v=todo.pop(); walls+=v==tuple(1-u[(t+1)%p] for t in range(p)); xs=[[]]
        for t in range(p):   # x is the column to the right of u, and has itself a column to its right
            xs=[x+[e] for x in xs for e in ((v[t]^u[(t+1)%p],) if not u[t] else (0,1)) if not(x and x[-1] and e!=1-u[t-1])]
        for x in map(tuple,xs):
            if not(x[-1] and x[0]!=1-u[-1]) and (x,u) not in seen: seen.add((x,u)); todo.append((x,u))
    return len(seen),walls
assert tree(14)==(196,0) and tree(28)==(1400,0)
print('7. all columns that fit beside the survivor: 196 pairs at 14 ticks, 1400 at 28, none is a wall')

# 8. small rings all sound different
seen=[]
for n in range(1,10):
    for v in range(2**n):
        y=[v>>i&1 for i in range(n)]; s=''
        for t in range(40): s+=str(y[-1]); y=grow(y,1-y[-1])
        seen.append(s)
seen.sort(); common=max(next(i for i in range(40) if a[i]!=b[i]) for a,b in zip(seen,seen[1:]))
assert len(set(seen))==1022
print('8. the',len(seen),'rings of up to 9 cells: all histories of the last cell differ, the closest two after',common,'equal letters')

# 9. every repeating word that wall.cpp finds beside a wall happens from a finite start with the additions 100100...
def grow_beside(x,v,wall):
    r=[1]+x+[wall]
    return [v]+[r[i-1]^(r[i]|r[i+1]) for i in range(1,len(x)+1)]
found=[]
for line in open(__file__.replace('replay.py','wall.txt')):
    if ' wall beside ' not in line: continue
    wall=int('black' in line); w=word(line.split()[-1]); W=[[wall]*36,w]      # columns from the wall outwards, 36 ticks each
    while len(W)<200: a,c=W[-2],W[-1]; W.append([c[(t+1)%36]^(c[t]|a[t]) for t in range(36)])
    col=lambda j,t: W[j+1][t%36]
    n,s=next((n,s) for n in range(1,60) for s in range(36)
             if all(col(n+t,s+t) and col(n+t,s+t+1)==col(n+t+3,s+t+4) for t in range(100)))
    x=[col(j,s) for j in range(n)][::-1]; y=x[:]
    for t in range(1500): assert y[-1]==w[(s+t)%36]; y=grow_beside(y,col(n+t%36,s+t+1),wall)
    adds=''.join(str(col(n+t,s+t+1)) for t in range(3)); assert sorted(adds)==['0','0','1']
    found.append(('black' if wall else 'white')+' wall, '+''.join(map(str,x))+' with '+adds)
print('9. the words of period 36, each from its shortest start:',' | '.join(found))
