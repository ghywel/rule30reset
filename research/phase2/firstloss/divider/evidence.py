"""Direct checks of the history extrema, the residual words and the old R435 driver."""
from pathlib import Path
from scalar import data,row_hits,bits
from glue import c0

def cost(cols,s,p,short):
    L=sorted((j,i) for i,j in row_hits(cols,s) if not short or j==i+2)
    if not L:return None
    t=s
    for k in range(L[0][0]-1,0,-1):
        t-=1
        while not cols[k][t%(2*p)]:t-=1
    return s-t

def advance(row,i):
    # Inclusive prefix, without any packed bit arithmetic.
    z=[0,i]
    for a,b,c in zip(row,row[1:],row[2:]):
        z.append(a^(b|c))
    if row[-1]:
        z.append(1-row[-2])
    return z

def dry(row):
    return all(len(x)%3!=1 for x in ''.join(map(str,row)).split('0')[:-1])

def allowed(code):
    numeral=next(v for v in Path('../dry/PairedSpacing.lean').read_text().split() if v.startswith('0x'))
    pairs=[(i%64,i//64) for i in range(4096) if (int(numeral,16)>>(4*i))&15==8]
    assert len(pairs)==150 and set(pairs)=={(y,x) for x,y in pairs}
    if code[0]:code=[1-x for x in code]
    def follow(q,flip):
        row=[0,flip,1]+bits(q,6)
        for u in code[1:]:row=advance(row,u^flip)
        return row
    out=[]
    for q,r in pairs:
        a,b=follow(q,0),follow(r,1)
        if dry(a) and dry(b):out.append((a,b))
    print(''.join(map(str,code)),len(out),'of 150 initial pairs still unresolved')
    return out

def run():
    n=0
    for line in Path('cost.txt').read_text().splitlines():
        w=line.split()
        if w[0]=='cap':
            cap,m,x,s,h=int(w[1]),int(w[3]),int(w[5],16),int(w[7]),int(w[9])
            cols=data(32,x,256)
            choices=[]
            for t in [s,s+32]:
                ends=[j for i,j in row_hits(cols,t) if cap==70 or j-i==2]
                assert ends
                choices.append((min(ends),cost(cols,t,32,cap==88)))
            print('joint cap',cap,'first endpoints and costs',choices)
            assert min(c for end,c in choices if end<=cap)==m
            assert choices[h][0]<=cap and choices[h][1]==m
            continue
        if w[0]=='p':
            p=int(w[1]); k=0
            continue
        m,x,s,h=int(w[1]),int(w[3],16),int(w[5]),int(w[7])
        c=data(p,x,256)
        a,b=[cost(c,t,p,k>=2) for t in (s,s+p)]
        if m:
            assert (a,b)[h]==m
            assert (max if k%2 else min)(r for r in (a,b) if r)==m
            n+=1
        else:assert k==3 and p==1 and (a is None or b is None)
        k+=1
    print('backward visit records',n)
    assert not allowed([0]*32)
    assert allowed(bits(0x04800000,32))
    assert allowed([c0[i%32] for i in range(13-31,14)])
    c=data(32,0x1466ce5a,70)
    hits=[row_hits(c,s) for s in [18,50]]
    assert len(c)==71 and min(j for i,j in hits[0]|hits[1])==70
    print('first hit at 70',hits)
    assert allowed([c[1][t%64] for t in range(18-31,19)])
if __name__=='__main__':run()
