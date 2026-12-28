# Independent numeric test of the S69 statements on the single seed, in moving coordinates j = row + column.
# A cell (t, j) here is row t, diagonal j; the strike step is (t, j) -> (t, j-1) if black there, else (t+1, j+1).
import sys
def rows(J, T, n):
    m=(1<<J)-1; r=1
    for t in range(T): r=((r<<2)^((r<<1)|r))&m
    out=[]
    for t in range(n): out.append(r); r=((r<<2)^((r<<1)|r))&m
    return out
def test(P,J,T):
    # four more diagonals, with their true colours, for the words that reach over the wall
    R=rows(J+5,T,2*P+1); assert all((r>>J)&1==0 for r in R), 'wall'
    M=(1<<J)-1
    assert all((R[s]&M)==(R[s+P]&M) for s in range(P+1)), 'period'
    B=lambda s,j: j>=0 and (R[s]>>j)&1
    starts=[[j for j in range(J) if B(s,j) and not B(s,j-1)] for s in range(P)]
    par={}
    def find(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    for s in range(P):
        for j in starts[s]: par[(s,j)]=(s,j)
    child={}
    for s in range(P):
        for j in starts[s]:
            c=j+1
            assert B(s+1,c)
            while B(s+1,c-1): c-=1
            child[(s,j)]=((s+1)%P,c)
            par[find((s,j))]=find(child[(s,j)])
    comps={}
    for a in par: comps.setdefault(find(a),[]).append(a)
    births={k:0 for k in comps}; merg={k:0 for k in comps}
    kids=set(child.values())
    for s in range(P):
        w=lambda j,pat: all(bool(B(s,j+i))==(c=='1') for i,c in enumerate(pat))
        for j in range(-2,J+1):
            # word 11000 centred at column z of row s; the new cell (s+1,z) has diagonal j+3 when the word starts at j
            if w(j,'11000'):
                a=((s+1)%P,j+3); assert a in par and a not in kids, ('birth',s,j)
                births[find(a)]+=1
            if w(j,'01001'):
                a=(s,j+1); assert a in par and child[a]==child[(s,j+4)]
                merg[find(a)]+=1
    assert len([a for a in par if a not in kids])==sum(births.values())
    assert births==merg
    # settled run starts in phase 0
    settled={}
    for j in starts[0]:
        a=(0,j)
        for _ in range(P): a=child[a]
        # strike back at the start after one period
        if a==(0,j): settled.setdefault(find(a),[]).append(j)
    assert set(settled)==set(comps) and all(len(v)==1 for v in settled.values())
    single=0
    for k,v in comps.items():
        one=all(sum(1 for a in v if a[0]==s)==1 for s in range(P))
        assert one==(births[k]==0); single+=one
    print(f'P={P} J={J} T={T}: clusters {len(comps)}, births {sum(births.values())}, mergers {sum(merg.values())}, one run per row {single}')

for P,J,T in [tuple(map(int,a.split(','))) for a in sys.argv[1:]]: test(P,J,T)
