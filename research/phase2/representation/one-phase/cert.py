"""Emit untrusted packed witnesses. OnePhase.lean checks every inequality and edge."""
from classes import cases, layers, G
from windows import orient
from pathlib import Path
import sys

vals, f, _ = G
edges = [(x,vals[j]) for x,E in zip(vals,f) for j in sorted(E)]
limits=dict(white=(2,4),black=(8,8),sparse=(4,6),sparseB=(6,8),
            short=(6,9),pair=(5,3),cut=(2,2))
cases["cut"] = lambda x:int(orient(x,6)<24)

def ranks(name):
    l,r=limits[name]
    c=[(x%2,cases[name](x)) for x in vals]
    L,R=layers(c,f)
    left,right=L[min(l,len(L)-1)],R[min(r,len(R)-1)]
    live=left & right
    bad={(i,j) for i,j in live if c[i][0]!=c[j][0]}
    work=list(bad)
    while work:
        i,j=work.pop()
        for a in f[i]:
            for b in f[j]:
                if (a,b) in live and (a,b) not in bad:
                    bad.add((a,b))
                    work.append((a,b))
    def depth(layers,ij,n):
        return next((k for k,S in enumerate(layers[:n+1]) if ij not in S),n+1)
    def field(i,j):
        ij=(i,j)
        v=depth(L,ij,l)+16*depth(R,ij,r)
        if ij in bad:
            # All six-step forecasts must coincide on this forward closure.
            a,b=i,j
            for k in range(6):
                v+=c[a][0]<<(8+k)
                a,b=next((p,q) for p in f[a] for q in f[b] if (p,q) in bad)
        return v
    rows=[0]*128
    for i,x in enumerate(vals):
        rows[x]=sum(field(i,j)<<(14*y) for j,y in enumerate(vals))
    return rows

def witnesses():
    yield 'def edges : List (Nat × Nat) := ['+',\n  '.join(f'({x},{y})' for x,y in edges)+']'
    for name,(l,r) in limits.items():
        a=ranks(name)
        yield f'def {name} : Cert := ⟨{name}Obs, {l}, {r}, #[\n  '+',\n  '.join(map(hex,a))+']⟩'
        yield f'theorem {name}_ok : valid {name} = true := by decide +kernel'

if __name__=="__main__":
    src=Path(__file__).with_name('OnePhase.lean.in').read_text()
    defs,*proofs=witnesses()
    assert src.count('-- EDGES')==src.count('-- TABLES')==1
    print(src.replace('-- EDGES',defs).replace('-- TABLES','\n'.join(proofs)))
