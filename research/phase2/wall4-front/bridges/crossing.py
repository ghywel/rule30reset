"""Opposite child test across a short returned gap. Bit 0 is earliest."""
from functools import lru_cache
from collections import Counter
from limits import left_words, admits
from cones import entrances, test


def opposite(s, n):
    z = 1   # first child is initially zero on the original tick
    for j in range(n):
        z |= (((z >> j) ^ (s >> j)) & 1) << (j+1)
    return z


def follow(a,b,h,initial):
    """One temporal column. Low h bits supplied. Relies only on earlier columns."""
    x=initial
    for j in range(h-1):
        x |= (((a >> j) ^ ((b|x) >> j)) & 1) << (j+1)
    return x


@lru_cache(None)
def allowed(z, length, bound):
    # For every possible history keep an enclosing pair of suffixes.
    live={(z, (1<<length)-1, length)}
    possible=set()
    for j in range(3,bound+1):
        new=set()
        for a,b,h in live:
            if (a & ~b & ((1<<(h-1))-1)) == 0 and (b & ~a & ((1<<(h-1))-1)) == 0:
                # A white output column needs a=b at every input tick.
                possible.add(j)
            if j==bound:
                continue
            if b:
                r=(b & -b).bit_length()  # first known black at index r-1
                if r>=h:
                    return possible | set(range(j+1,bound+1))
                c=follow(a,b,h,0) >> r
                new.add((b>>r,c,h-r))
            else:
                for x in (0,1):
                    new.add((b,follow(a,b,h,x),h))
        if len(new)>4096:
            print("unresolved suffix cap",j)
            return possible | set(range(j+1,bound+1))
        live=new
    return possible


def periodic(word):
    """If the complementary child were exactly periodic, propagate to a repeat."""
    h=len(word)
    a,b=int(word[::-1],2),(1<<h)-1
    seen={}
    j=2
    while (a,b) not in seen:
        seen[a,b]=j
        assert b
        cycles=[c for x in (0,1) if ((c:=follow(a,b,h+1,x)) >> h)==x]
        assert len(cycles)==1
        a,b=b,cycles[0] & ((1<<h)-1)
        j+=1
        if b==0:
            return 'white',j
    return 'repeats',seen[a,b],j-seen[a,b]


def run():
    print('opposite 5-periodic child',periodic('10001'),flush=True)
    targets=sorted({x for x in entrances() if test(x)[0]!='excluded'},key=len)
    assert len(targets)==86
    for n in (320,600,1200,1800):
        words=left_words(n)
        tally=Counter()
        remaining=set()
        for x in targets:
            g=len(x)-1
            for s in words:
                if admits(x,s,n):
                    ok=g in allowed(opposite(s,n),n+1,513)
                    tally[ok]+=1
                    if ok:
                        remaining.add(g)
        print(n,len(words),tally,'unresolved gaps',sorted(remaining),flush=True)
        if not remaining:
            break

if __name__=='__main__':
    run()
