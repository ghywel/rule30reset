"""claudeM5: which hypotheses does the two-tick theorem need? Sites grow to the WEST. Full rows, physical coordinates.
E(U) = sum w(j)U(j) - sum w(j+1)F(U)(j) with w(j)=j+C. Theorem: E(U) <= E(F X) for legal U between X and Z=F(F X), equality only at U=F X."""
import itertools,sys,time
S=3
def F(x): return (x>>1)^(x|(x<<1))          # bit j+1 is the west neighbour
def bits(v): 
    while v: b=v&-v; yield b.bit_length()-1; v^=b
def count(v): return bin(v).count('1')
def mom(v): return sum(bits(v))
def run(W,rel):
    """rel: set of dropped conditions among w1,w2 (white sites tick 1,2), i1,i2 (isolation)"""
    ties=0;viol=[];n=0
    for x0 in range(1,1<<W,2):
        x=x0<<S; y=F(x); z=F(y)
        full=(1<<(W+2*S))-1
        # candidates U: free on black sites of x; on white sites free too if w1 is dropped (within the light cone)
        free=(full&~3&~(3<<(W+2*S-2))) if 'w1' in rel else x
        base=y&~free
        s=free
        while True:
            u=base|s
            if u!=y:
                ok=('i1' in rel or not((x&u)&((x&u)<<1))) and ('i2' in rel or not((u&z)&((u&z)<<1)))
                if ok and 'w2' not in rel: ok=((z^F(u))&~u)==0
                if ok:
                    n+=1
                    dc=(count(u)-count(F(u)))-(count(y)-count(z)); dm=(mom(u)-mom(F(u)))-(mom(y)-mom(z)) - (count(F(u))-count(z))
                    # pairing p(j)<=q(j+1): p,q from d at j and g at j-1
                    fu=F(u); pj=[((u&~y)>>j&1)+((z&~fu)>>(j-1)&1 if j else 0) for j in range(W+2*S+3)]
                    qj=[((y&~u)>>j&1)+((fu&~z)>>(j-1)&1 if j else 0) for j in range(W+2*S+4)]
                    if any(pj[j]>qj[j+1] for j in range(W+2*S+3)):
                        if len(viol)<2: viol.append((bin(x0),bin(u>>S-1),bin(y>>S-1),dc,dm))
                        else: viol.append(0)
                    if dc==0 and dm==0: ties+=1
            if s==0: break
            s=(s-1)&free
    return n,len(viol),viol[:2],ties
t=time.time()
for rel in ((),('i1',),('i2',),('i1','i2'),('w2',),('w1',),('w1','i1','i2')):
    W=6 if 'w1' in rel else 11
    print(rel or 'all conditions','width',W,'false middle rows %d, pairing fails %d %s, count and moment tie %d'%run(W,rel),round(time.time()-t,1),flush=True)
