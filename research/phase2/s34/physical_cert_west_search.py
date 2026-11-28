"""Conditional location of two-parity falls on a golden western trace.

Subset D forces a mixed site when all phase choices on D leave only cyclic
components with one successor per vertex. Such components force the driving
golden sequence to be eventually periodic, excluded by Jen beside the
already periodic centre. Minimality here concerns this golden-trace test.
"""
from itertools import combinations, product
import sys

from period_two_west import backward, has_nonperiodic_path


def get_records(lo,hi):
    length = (hi+3)//2
    words = [w for w in product(range(2),repeat=length)
             if all(a or b for a,b in zip(w,w[1:]))]
    nodes = {w:i for i,w in enumerate(sorted({w[:-1] for w in words} | {w[1:] for w in words}))}
    masks = [0] * (2*(hi-lo+1))
    edges = []
    for k,w in enumerate(words):
        edges.append((nodes[w[:-1]],nodes[w[1:]]))
        for d in range(lo,hi+1):
            trace=backward(w,d)
            for p in range(2):
                if trace[p:p+2] == [1,0]:
                    masks[2*(d-lo)+p] |= 1<<k
    return len(nodes),edges,masks


def minimal(lo=9,hi=17):
    n,edges,masks=get_records(lo,hi)
    total=(1<<len(edges))-1
    cache={}
    def branches(allow):
        if allow not in cache:
            graph=[[] for _ in range(n)]
            rest=allow
            while rest:
                bit=rest & -rest
                u,v=edges[bit.bit_length()-1]
                graph[u].append(v)
                rest ^= bit
            cache[allow]=has_nonperiodic_path(graph)
        return cache[allow]
    forces=[]
    for size in range(1,hi-lo+2):
        for ds in combinations(range(lo,hi+1),size):
            if any(set(k).issubset(ds) for k in forces):
                continue
            def some_survives(i,allowed):
                if not branches(allowed):
                    return False
                if i==len(ds):
                    return True
                idx=2*(ds[i]-lo)
                return any(some_survives(i+1,allowed & ~masks[idx+p]) for p in range(2))
            if not some_survives(0,total):
                forces.append(ds)
                print('minimal',ds,flush=True)
    print('states',n,'edges',len(edges),'masks',len(cache),'total minimal sets',len(forces),flush=True)


if __name__=="__main__":
    minimal(*(map(int,sys.argv[1:])))
