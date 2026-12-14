"""Sharper variants of frequency.py and a check on the capped ancestral cases."""
from collections import Counter
from fractions import Fraction
from frequency import children, cycles, assess, np
from backwards import valid, readout, paired_grammar
from cones import entrances, classify, test, nexts


def ends(z,h,width):
    flag=0
    worlds={(z,(1<<h)-1,1+(z>>(h-1)))}
    for j in range(3,width+1):
        new=set()
        for a,b,r in worlds:
            for c in children(a,b,h):
                if c>>(h-1):
                    new.add((b,c,(r+1)%3))
                elif r!=1:
                    new.add((b,c,0))
                    if c==0:
                        flag |= 1<<j
        worlds=new
    return flag | ((1<<width) if worlds else 0)


def bound(g):
    a,k,word=cycles(g)
    lo=Fraction(a,k)
    for f in sorted({Fraction(i,j) for j in range(1,17) for i in range(2*j+1)
                     if Fraction(i,j)>=lo}):
        answer=assess(g,f.numerator,f.denominator)
        if answer:
            return (word,str(lo),str(f),answer[-1])
    return word,str(lo),'unknown'


def end_test(h,l,w):
    features=np.array([ends(x,h,w) for x in range(1<<h)])
    left=np.array([valid(readout(x,l),False) for x in range(1<<l)])
    a=np.arange(1<<(h+l))
    ok=left[((a ^ (a>>1))>>(h-1))%len(left)]
    for width in ([*range(5,w+1)] if h==9 else [w]):
        g=(ok & ((features[a%len(features)]>>width)&1)).astype('int16')
        both=g+g[::-1]
        print(h,l,width,'ordinary',bound(g),'paired sum',bound(both),
              'double candidates',np.count_nonzero(both==2),flush=True)
        if width==w:
            for v in (g,both):
                counts=np.zeros(len(v)//2,dtype='int16')
                top=[]
                for _ in range(40):
                    counts=(v+np.repeat(counts,2)).reshape(2,len(counts)).max(axis=0)
                    top.append(int(counts.max()))
                print("windows",top)


def left_words(n):
    live=[1]
    for r in range(2,n+1):
        live=[v for w in live for v in nexts(w,r)
              if valid(readout(v,r),True) and paired_grammar(readout(v,r))]
    return live


def admits(x,s,n):
    width=len(x)
    y=int(x[::-1],2)
    for _ in range(n):
        y=((y<<2)^(y | (y<<1))^((s&1)<<1)) & ((1<<width)-1)
        if y>>(width-1):
            return False
        s>>=1
    return True


def join():
    # The earlier missed segment extends strictly farther than the observed 2n.
    targets={x for x in entrances() if test(x)[0]!='excluded'}
    for n in (32,128,320,600):
        live=left_words(n)
        tally=Counter()
        for x in targets:
            runs=classify(x)
            shape='ring' if set(runs)=={6} else 'other'
            count=sum(admits(x,s,n) for s in live)
            tally[shape,count]+=1
            if n==600 and shape=='other' and count:
                print('remaining',len(x)-1,runs[:6],count)
        print('left bits',n,'histories',len(live),tally,flush=True)


if __name__=='__main__':
    end_test(9,10,18)
    end_test(10,11,20)
    join()
