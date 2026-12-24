"""Can a finite Rule 30 band force completed returns longer than four?
Rows use bit 0 west. A mask letter bans wins of that colour at its column.
SCC tests are only necessary for survival, never sufficient for a seed.
"""
from pathlib import Path
from itertools import product
from collections import defaultdict
from math import gcd
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]/"modulus-two"))
from claudeM5_two_certs import step, scc, heights


def good4(word, b):
    # Forbid a win by b in both readings of the four letters.
    for x in (word, word[::-1]):
        if all(2*x[:j].count(b) > j for j in range(1,5)):
            return False
    return True


def allowed(x,y,ban):
    # x determines times 0,1,2 and y determines times 1,2,3 on the test band.
    w = len(ban)+4
    r = step(w,0,0,x)
    s = step(w,0,0,r)
    t = step(w,0,0,step(w,0,0,y))
    # forbid bbb and bb!bb, b!bbb, for a two-sided recurrent path
    m = ((1<<len(ban))-1)<<2
    b = int(ban[::-1],2)<<2
    a,c,d,e = (~(z^b)&m for z in (x,r,s,t))
    return not ((a&c&d)|(c&d&e)|(a&e&(c|d)))


def retain(ban, rows):
    w = len(ban)+4
    ix = {x:i for i,x in enumerate(rows)}
    graph = []
    for x in rows:
        targets = {step(w,l,r,x) for l,r in product(range(2),repeat=2)}
        graph.append([ix[y] for y in targets if y in ix and allowed(x,y,ban)])
    comp,n = scc(graph)
    _,mem = heights(graph,comp,n)
    keep = set()
    for i,group in enumerate(mem):
        if len(group)<2: continue
        dist = {group[0]:0}
        q = [group[0]]
        period = 0
        for v in q:
            for u in graph[v]:
                if comp[u]!=i: continue
                if u not in dist:
                    dist[u]=dist[v]+1
                    q.append(u)
                else:
                    period=gcd(period, dist[v]+1-dist[u])
        assert period>0 and len(q)==len(group)
        base = {}
        change = 0
        for v in q:
            change |= rows[v]^base.setdefault(dist[v]%period,rows[v])
        # At most one column can be periodic for any row with a leftmost black.
        if w-change.bit_count() <= 1:
            keep.update(rows[v] for v in q)
    return keep


def main(limit, budget):
    for b in '01':
        for x in map(''.join,product('01',repeat=4)):
            a,c,d,e=(v==b for v in x)
            # The added bbb test is implied by a win, whichever side it touches.
            assert good4(x,b)==(not ((a and c and d) or (c and d and e) or (a and e and (c or d))))
    prev = {'':set(range(16))}
    for m in range(1,limit+1):
        curr={}
        for lo in prev:
            for b in '01':
                mask=lo+b
                if mask[1:] not in prev: continue
                right=prev[mask[1:]]
                rows=[x+(z<<(m+3)) for x in prev[lo] for z in (0,1)
                      if (x>>1)+(z<<(m+2)) in right]
                kept=retain(mask,rows)
                if kept: curr[mask]=kept
        print(m,len(curr),sum(map(len,curr.values())),max(map(len,curr.values()),default=0),
              ' '.join(list(curr)[:8]),flush=True)
        if not curr or sum(map(len,curr.values()))>budget: break
        prev=curr


if __name__=="__main__":
    main(24,300000)
