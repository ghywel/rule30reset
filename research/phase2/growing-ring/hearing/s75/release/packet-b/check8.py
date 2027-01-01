"""R552. Independent edge construction and integer cycle test for S75 at period 8.
Run with python3 -I check8.py. No kit files or third-party packages needed.
The three counts are window width, candidate states, and states retained.
"""
from itertools import product

def components(E):
    # Tarjan with an explicit stack of open paths.
    number, low, active, pool = {}, {}, [], set()
    for start in E:
        if start in number:
            continue
        stack=[(start,None)]
        while stack:
            v,edges=stack[-1]
            if edges is None:
                low[v]=number[v]=len(number)
                pool.add(v)
                active.append(v)
                edges=iter(E[v])
                stack[-1]=(v,edges)
            for u,_ in edges:
                if u not in number:
                    stack.append((u,None))
                    break
                if u in pool:
                    low[v]=min(low[v],number[u])
            else:
                stack.pop()
                if stack:
                    parent=stack[-1][0]
                    low[parent]=min(low[parent],low[v])
                if low[v]==number[v]:
                    group=set()
                    while True:
                        u=active.pop()
                        group.add(u)
                        pool.remove(u)
                        if u==v: break
                    if len(group)>1 or any(u==v for u,_ in E[v]):
                        yield group

def tick(row):
    return tuple(a ^ (b|c) for a,b,c in zip(row[-1:]+row,row,row[1:]+row[:1]))
def advance(S):
    return {tick(r) for r in S}
S=set(product(range(2),repeat=8))
for _ in range(16):
    S=advance(S)
assert advance(S)==S
S={s for s in S if any(a==b for a,b in zip(s,s[1:]))}
pre={tick(s):s for s in S}
assert pre.keys()==S
# Can the next row be wholly correct after a first difference at 0?
for e in S:
    t=tick(e)
    pairs={(e[-1],1-e[0])} if e[-1] else set()
    seen=set()
    i=0
    while pairs:
        assert (i,frozenset(pairs)) not in seen
        seen.add((i,frozenset(pairs)))
        pairs={(v,w) for u,v in pairs for w in (0,1) if u^(v|w)==t[i]}
        i=(i+1)%8
print(len(S),'non-checkerboard phases at tick 16, no finite-time merger thereafter')

def edges(r,w):
    # Coordinates relative to the new first difference. Fill its predecessor
    # right to left until synchronized, or until a pair and phase repeat.
    s=pre[r]
    for pair in product(range(2),repeat=2):
        y=pair
        for z in w[::-1]:
            y=(z^(y[0]|y[1]),)+y
        i=-1
        visited=set()
        while (i%8,y[:2]) not in visited:
            if y[:2]==(s[i%8],s[(i+1)%8]):
                q=next(k for k,v in enumerate(y,i) if v!=s[k%8])
                assert q<=1
                yield ((s[q%8:]+s[:q%8],y[q-i:q-i+len(w)]),-q)
                break
            visited.add((i%8,y[:2]))
            y=(r[i%8]^(y[0]|y[1]),)+y
            i-=1

def fast(E,C):
    # A simple cycle of length <= n has positive transformed total iff
    # its mean displacement is >= 5/4, including equality. Start at all
    # vertices. An improvement at round n detects a positive cycle.
    n=len(C)
    arcs=[(u,v,(4*d-5)*(n+1)+1) for u in C for v,d in E[u] if v in C]
    D=dict.fromkeys(C,0)
    for _ in range(n):
        H=D.copy()
        for u,v,z in arcs:
            H[v]=max(H[v],D[u]+z)
        if H==D: return False
        D=H
    return True

keep={(r,(1-r[0],)+w) for r in S for w in product(range(2),repeat=5)}
for n in range(6,57):
    E={u:{(v,d) for v,d in edges(*u) if v in keep} for u in keep}
    alive=set().union(*(C for C in components(E) if fast(E,C)))
    print(n,len(E),len(alive))
    if not alive: break
    keep={(r,w+(a,)) for r,w in alive for a in (0,1)}
assert n==56 and not alive
