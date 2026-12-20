"""Check bill.txt by grouping forward joint pasts at each depth."""
import sys
from pathlib import Path

def count(X, Y):
    # X=2*C+W, Y here stores the two current *raw* neighbours in order W,E.
    # Only white dates can cancel, since at black both effective east bits are one.
    H = len(X)
    dates = [i for i,v in enumerate(X) if v<2]
    depth, d = 0, [0]*H
    key = [0]*H
    while dates:
        # Only extend locations already known to have some competing prior.
        # A match at depth j+1 also matches at every smaller depth.
        answers = set()
        for v in dates:
            if depth:
                key[v] |= X[v-depth] << (2*depth)
            answers.add(key[v] | Y[v])
        keep = []
        for v in dates:
            if (key[v] | (3 ^ Y[v])) in answers:
                d[v] = depth+1
                if v>depth: keep.append(v)
        depth += 1
        dates = keep
    hits=[0]*(H//2)
    for t,length in enumerate(d):
        for s in range(t-length+1,min(t+1,H//2)):
            hits[s]+=1
    high=max(hits)
    z=[s for s,h in enumerate(hits) if h==0]
    if H==1048576:
        assert (len(z),z[0],z[-1])==(464,1053,522756)
        for s in [z[0],z[-1]]:
            # Independent forward test, include every partner start.
            for u in range(H):
                if u==s or X[s]>>1!=X[u]>>1: continue
                v,w=s,u
                while v<H and w<H:
                    c=X[v]>>1
                    assert c==X[w]>>1
                    if Y[v]>>1!=Y[w]>>1 or (not c and Y[v]!=Y[w]):
                        assert c or Y[v]^Y[w]!=3
                        break
                    v+=1
                    w+=1
            print(s, ''.join(str(x>>1) for x in X[s:s+40]))
    print("Uncharged",len(z),z[:1],z[-1:])
    denom=1<<high
    num=sum(denom>>h for h in hits)
    return [H,sum(d),max(d),sum(x>0 for x in d),min(hits),high,(num+denom-1)//denom]

def main():
    if not __debug__: raise RuntimeError("Enable assertions.")
    X,Y=bytearray(),bytearray()
    for line in Path(sys.argv[1]).read_bytes().splitlines():
        c,w,e=(x-48 for x in line)
        if X: assert c==((Y[-1]>>1)^((X[-1]>>1)|(Y[-1]&1)))
        X.append(2*c+w)
        Y.append(2*w+e)
    for row in Path(sys.argv[2]).read_text().splitlines()[1:]:
        cols=row.split()
        expect=list(map(int,cols[:2]+cols[4:]))
        n=expect[0]
        actual=count(X[:n],Y[:n])
        assert actual==expect,(actual,expect)
        print("Passed",n)

if __name__=="__main__": main()
