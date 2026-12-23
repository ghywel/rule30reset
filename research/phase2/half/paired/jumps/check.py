"""Exhaustive fixed-reference comparison of forward jumps and inverse run tests."""
def step(x):
    return (x<<2) ^ (x|(x<<1))

def bit(x,j):
    return x>>j&1

def predict(x,j,k):
    z=step(x)
    if not bit(x,j-1) or bit(z,j+1):return False
    count=0
    initial=True
    for i in range(j+2,j+k):
        if bit(z,i):count+=1
        else:
            if (count%3==1)!=initial:return False
            initial=False
            count=0
    return True

def main():
    from seed import origins,fast
    cases=0
    pairs=0
    best=0
    for E in range(2,11):
        for x in range(1,1<<(E+1),2):
            z=step(x)
            seen=set()
            for y in range(1,1<<(E+1),2):
                if x==y:continue
                j=((x^y)&-(x^y)).bit_length()-1
                u=z^step(y)
                e=(u&-u).bit_length()-1
                if e==E:seen.add(j)
                pairs+=1
            if len(seen)>best:
                best=len(seen)
                print('post-edge, reference low bits west first, origins',E,format(x,'0%db'%(E+1))[::-1],sorted(seen))
            assert seen==origins(x,z,E)==fast(x,z,E)
            assert len(seen)<=3
            for j in range(2,E-1):
                actual=any(((z^step(y))&((1<<E)-1))==0 for y in range((x&((1<<j)-1))+((1-bit(x,j))<<j),1<<E,1<<(j+1)))
                assert actual==predict(x,j,E-j)
                cases+=1
    print('pairs',pairs,'run checks',cases,'largest branching',best)
    assert best==3
if __name__=='__main__':main()
