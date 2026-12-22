"""Inside Condrey's A. Independent of the old outer prefix filter.
Run python3 -I -B component.py with numpy, cadical, lrat-check, cake_lpr installed.
"""
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from unrestricted import verify, formula, exclude

CASES=[
    (18,17,0,4376908629123008917481190333061586491749648110879221399),
    (2,5,1,31385508676933403819178942932997329271914356910771807833934),
]
def block(x):
    for c in (0,1,1,1): x=(2*x+c)^(x|(x>>1))
    return x

def graph():
    n=1<<20
    v=np.arange(n,dtype=np.uint32)
    g=np.stack([block(v+(h<<20)) % n for h in range(16)],1)
    past=v==825650
    while (larger:=past|past[g].any(axis=1)).sum()>past.sum(): past=larger
    future=v==825650
    while True:
        larger=future.copy()
        larger[g[future]]=True
        if np.array_equal(larger,future):break
        future=larger
    A=past&future
    assert A.sum()==14179
    return A

# Decision diagram bottom-up from the entire truth table. Row index is
# the low-endian 20-bit integer. The leaves 0,1 reject or accept.
def build(A):
    nodes=[None,None]
    layer=A.astype(np.int32)
    for i in range(19,-1,-1):
        kids,parents=np.unique(layer.reshape(2,1<<i).T,axis=0,return_inverse=True)
        layer=parents.ravel()+len(nodes)
        nodes.extend((i,int(a),int(b)) for a,b in kids)
    root=int(layer[0])
    # Exhaustively confirm this diagram on all 2^20 inputs.
    pairs=np.array([[0,0],[1,1]]+[[a,b] for i,a,b in nodes[2:]],dtype=np.int32)
    v=np.arange(1<<20,dtype=np.uint32)
    ptr=np.full(1<<20,root,dtype=np.int32)
    for i in range(20):ptr=pairs[ptr,(v>>i)&1]
    assert np.array_equal(ptr,A)
    return nodes,root

def data(w,diagram):
    # Need all 20 output sites on the final date to read A.
    text=formula(w,20).decode()
    head,body=text.split('\n',1)
    nv,nc=map(int,head.split()[2:])
    cl=[]
    nodes,root=diagram
    # A is a strongly connected component, so visits at the endpoints
    # force membership at every intermediate sample along this path.
    for base in [1,nv-19]:
        # Variable nv+1 is the false leaf and nv+2 is the true leaf.
        cl.extend([[-(nv+1)],[nv+2],[nv+1+root]])
        for j,(i,a,b) in enumerate(nodes[2:],2):
            x=base+i
            y=nv+1+j
            cl.append([-y,x,nv+1+a])
            cl.append([-y,-x,nv+1+b])
        nv+=len(nodes)
    return (f'p cnf {nv} {nc+len(cl)}\n'+body+''.join(' '.join(map(str,c))+' 0\n' for c in cl)).encode()

if __name__=='__main__':
    A=graph()
    diagram=build(A)
    print('A size',A.sum(),'diagram nodes including leaves',len(diagram[0]),flush=True)
    for p,q,m,x in CASES:
        verify(p,q,m,m,x)
        for _ in range(43+2*m):
            assert A[x%(1<<20)]
            x=block(x)
        print('all sampled prefixes verified in A',flush=True)
        exclude(p,q,m+1,0,lambda w: data(w,diagram))
