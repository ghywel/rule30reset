"""Two histories with identical readouts. Exhaust the finite graph until a cycle or empty."""
from collections import Counter, defaultdict, deque
from itertools import product
from random import Random
import json

SEED = 6773142208330343057
rng = Random(SEED)


def detector(d, h, rule=14, salt=0):
    # offset 0 always read. Second sensor = cell d XOR a truth table on 1..d-1.
    # Look h more cells east so a spurious choice at d is not instantly free.
    top, base = d+h, 1 << (d-1)
    def update(a, u):
        row = a | (u << (top+1))
        return sum(((row >> (i-1) ^ (rule >> ((row >> i) & 3))) & 1) << i
                   for i in range(1,top+1))
    def inside(a): return (a>>1) % base
    def read(a): return (a & 1) + 2*(((a >> d) ^ (salt >> inside(a))) & 1)
    rows = range(2 << top)
    view = [read(a) for a in rows]
    pairs = [[] for _ in range(4)]
    for a in rows: pairs[view[a]].append(a)
    # Ordered pairs. Group by observations. Collapse is absorbing on the observed interval.
    nxt = [sorted(set(update(a,u) | l for u,l in product((0,1),repeat=2))) for a in rows]
    out, rev = {},defaultdict(list)
    for xs in pairs:
        for a,b in product(xs,repeat=2):
            if inside(a)==inside(b): continue
            key = a,b
            out[key]=[]
            for x,y in product(nxt[a],nxt[b]):
                if view[x]==view[y] and inside(x)!=inside(y):
                    out[key].append((x,y))
                    rev[x,y].append(key)
    size=len(out)
    assert size==4*base*(base-1)*(1<<(2*h))
    deg = {k:len(v) for k,v in out.items()}
    q=deque((k,1) for k,v in deg.items() if v==0)
    depth=0
    while q:
        k,depth=q.popleft()
        for p in rev[k]:
            deg[p]-=1
            if not deg[p]: q.append((p,depth+1))
    live = [k for k in out if deg[k]]
    trace={}
    if live:
        k=live[0]
        while k not in trace:
            trace[k]=len(trace)
            k=next(v for v in out[k] if deg[v])
        cycle=list(trace)[trace[k]:]
        # A directed cycle in a truncated graph need not continue on the full lattice.
        return dict(states=size,live=len(live),cycle=cycle)
    return dict(states=size,live=0,longest=depth)


def schedule():
    for d in range(2,9):
        for h in range(min(3,8-d)+1):
            yield 'bare',d,h,14,0
    for g in range(16):
        for d in range(2,6):
            yield 'rule',d,1,g,0
    for d in range(2,6):
        B=1 << ((1 << (d-1))-1)
        # Negating the second report changes no equality. Fix truth-table entry 0.
        for s in (range(B) if d<=4 else sorted(rng.sample(range(B),96))):
            yield 'salt',d,1,14,2*s


if __name__=='__main__':
    rows=[]
    for tag,d,h,r,s in schedule():
        rows.append(dict(tag=tag,d=d,h=h,g=r,salt=s,**detector(d,h,r,s)))
    print(json.dumps(rows,separators=(',',':')))
