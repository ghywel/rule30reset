"""First collision of p-bit block sums. Run with M304's seed20.cols."""
from pathlib import Path
import sys


def primes(n):
    return [p for p in range(5,n+1,2) if all(p%d for d in range(3,int(p**.5)+1,2))]


def first(c,p,q,cap):
    seen={0:0}
    total=0
    assert ((1<<p)-1)%q==0 and q>1
    for j in range(1,min(q,cap)+1):
        block=c[p*j:p*(j+1)]
        assert len(block)==p
        total=(total+int(block,2))%q
        if total in seen:
            i=seen[total]
            if j*p<=4096:
                assert int(c[(i+1)*p:(j+1)*p],2)%q==0
            return i,j,c[p:(j+1)*p-j]==c[p+j:(j+1)*p]
        seen[total]=j
    assert cap<q
    return None


def main(c):
    assert len(c)>=1048576
    # Check the full-modulus classification for every primitive clock through 8.
    count=0
    for d in range(1,9):
        for n in range(1<<d):
            w=format(n,'0%db'%d)
            if w in (w+w)[1:-1]: continue
            for p in primes(31):
                if d>=p:continue
                z='0'*p + w*(p+2)
                assert first(z,p,(1<<p)-1,d)==(0,d,True)
                count+=1
    print('primitive clock controls',count)
    print('p modulus first_i first_j repeats_at_j')
    for p in (5,7,11,13,17,19,23,29,31,37):
        m=(1<<p)-1
        for q in sorted({m,next((x for x in range(2*p+1,min(m,200000)+1,2*p) if m%x==0),m)}):
            result=first(c,p,q,len(c)//p-1)
            print(p,q,*(result or ('-', '>'+str(len(c)//p-1),'-')))
    pp=primes(1750)
    for p in pp:
        assert (p//3+1)*p<=len(c)
        r=first(c,p,(1<<p)-1,p//3)
        assert r is None, (p,r)
    print('No collisions through floor(p/3) for',len(pp),'prime lengths',pp[0],'through',pp[-1])


if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    main(''.join(x[0] for x in Path(sys.argv[1]).read_text().splitlines()))
