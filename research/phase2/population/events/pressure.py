"""Sharp minimum neighbour breaks for a specified, complete word after two whites.
Requires python-sat. Only the strict east is free, as in Rule30Realization.
"""
import sys
from itertools import product
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
from words import bits, scan, life

def quiet(l,r):
    return [k for k in range(len(l)-1) if l[k:k+2]=='00' or r[k:k+2]=='00']

def replay(w,y):
    c='00'+w+'0'
    l=r=''
    for a,b in zip(c,c[1:]):
        l+=str(int(b)^(int(a)|(y&1)))
        r+=str(y&1)
        y=(y<<1)^(y|(y>>1))^int(a)
    return l[1:],r[1:]

def minimise(w):
    c=list(map(int,'00'+w+'0'))
    n=len(w)+2
    pool=IDPool()
    cnf=[]
    def gate(fun,*ins):
        out=pool.id()
        for v in product([0,1],repeat=len(ins)):
            cnf.append([(-a if b else a) for a,b in zip(ins,v)]+[out if fun(*v) else -out])
        return out
    z=pool.id()
    cnf.append([-z])
    init=[pool.id() for _ in range(n)]
    row=init
    east=[];west=[]
    for i in range(n):
        east.append(row[0])
        west.append(gate(lambda a:c[i+1]^(c[i]|a),row[0]))
        v=[-z if c[i] else z]+row
        row=[gate(lambda a,b,d:a^(b|d),*v[j:j+3]) for j in range(len(row)-1)]
    breaks=[gate(lambda a,b,d,e:(not(a or b)) or (not(d or e)),
                 west[i-1],west[i],east[i-1],east[i]) for i in range(2,n)]
    lo,hi=0,len(w)
    best=None
    while lo<=hi:
        m=(lo+hi)//2
        bound=CardEnc.atmost(lits=breaks,bound=m,vpool=pool,encoding=EncType.totalizer)
        with Solver(name='cadical195',bootstrap_with=cnf+bound.clauses) as solver:
            if solver.solve():
                true=set(solver.get_model())
                y=sum(1<<i for i,k in enumerate(init) if k in true)
                hit=quiet(*replay(w,y))
                assert hit==[i for i,b in enumerate(breaks) if b in true] and len(hit)<=m
                best=(len(hit),y,hit)
                hi=len(hit)-1
            else:
                lo=m+1
    assert best is not None and lo==best[0]
    return best

def main(strip):
    l,c,r=[bits(strip,i) for i in (-1,0,1)]
    z=dict(scan(c))
    for t in [19,8,417,101,302,652710,113274,731765,834088,410986,872539]:
        w=z[t]
        minimum,y,hit=minimise(w)
        if len(w)<=10:
            assert minimum==min(len(quiet(*replay(w,j))) for j in range(1<<(len(w)+2)))
        heard=quiet(l[t-1:t+len(w)],r[t-1:t+len(w)])
        assert len(heard)>=minimum
        print(t,life(w),len(w),'seed',len(heard),'minimum',minimum,'east',hex(y),'offsets',hit,flush=True)

if __name__=='__main__':
    main(Path(sys.argv[1]).read_bytes())
