"""Do two observers at -2,+2 allow a permanently different centre?
Compare a black-first alternating reference to an arbitrary Rule 30
interior. East width d includes the observed +2. Outside inputs free.
"""
from itertools import product
from collections import Counter


def step(x, west, outside, width):
    return ((2*x+west)^ (x | ((x >> 1) + (outside << (width-1))))) & ((1<<width)-1)


def states(d):
    for x in range(1<<d):  # reference at sites +1..d
        for y in range(1<<(d+2)):  # physical at sites -1..d
            if (x>>1 ^ y>>3) & 1:
                continue
            # Once all three interior sites agree, the common inputs
            # force them to keep agreeing forever.
            if y & 7 != 3+4*(x&1):
                yield (x,y)


def build(d):
    graph = dict.fromkeys(states(d))
    for x,y in graph:
        edges=set()
        for e,f in product((0,1), repeat=2):
            z = step(x,1,e,d)
            kick=z&1
            # At the reference black tick -1 and 0 are both black,
            # at white they read 1-kick and 0. The shared -2 is kick
            # at both ticks, forced by continuing the alternation.
            w = step(y,kick,f,d+2)
            if (z>>1 ^ w>>3) & 1:
                continue
            for g,h in product((0,1),repeat=2):
                target=(step(z,0,g,d),step(w,kick,h,d+2))
                if target in graph:
                    edges.add((target,kick))
        graph[x,y]=edges
    return graph


def recurrent(graph):
    # Remove vertices with no continuation. Rank = longest surviving path + 1.
    rev={s:[] for s in graph}
    deg={s:len(vs) for s,vs in graph.items()}
    for s,vs in graph.items():
        for t,_ in vs:
            rev[t].append(s)
    live=set(graph)
    cur=[s for s in graph if not deg[s]]
    rounds=0
    while cur:
        rounds+=1
        nxt=[]
        for t in cur:
            live.remove(t)
            for s in rev[t]:
                deg[s]-=1
                if not deg[s]:
                    nxt.append(s)
        cur=nxt
    return live,rounds


def solve(d):
    g=build(d)
    assert len(g)==7*2**(2*d-2)
    live,steps=recurrent(g)
    print("width",d,"states",len(g),"live",len(live),"rounds",steps,
          "types",sorted(Counter((x&3,y&15,k) for (x,y) in live
                               for t,k in g[x,y] if t in live).items()),flush=True)
    return bool(live)


if __name__ == "__main__":
    for d in range(2,7):
        if not solve(d):
            break
