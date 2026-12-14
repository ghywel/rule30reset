"""Adjacent missed ticks. Extend both ways from a white divider."""
from collections import Counter
from backwards import readout, valid, paired_grammar


def nexts(w, n):
    return (w, w | 1 << (n-1))


def entrances():
    """All reversed simultaneous-miss segments starting 0011 at the shallow end."""
    live = [1]
    for n in range(2,257):
        new = []
        for w in live:
            for v in nexts(w,n):
                row = readout(v,n)
                if valid(row,True) and paired_grammar(row):
                    new.append(v)
                    # even gap, or odd gap completed with the white itself
                    for s in (row, row+'0'):
                        if len(s)>=6 and s.endswith('1100') and paired_grammar(s) and valid(s,True):
                            yield s[::-1]
        live = new


def parents(x, right=True):
    for b in '01':
        for c in ('0' if right else '01'):
            w = [int(c),int(b)]
            for v in x[:1:-1]:
                w.append(int(v) ^ (w[-1] | w[-2]))
            if w[-1]==0 and w[-3]==1:
                p = ''.join(map(str,reversed(w)))
                assert x[2:]==''.join(str(int(a)^(int(b)|int(c))) for a,b,c in zip(p,p[1:],p[2:]))
                yield p


def test(x,right=True,limit=2000):
    seen={x}
    layer={x}
    for depth in range(1,257):
        layer={p for y in layer for p in parents(y,right)}
        if x in layer:
            return 'cycle',depth
        if len(layer|seen)>limit:
            return 'cap',depth
        layer-=seen
        if not layer:
            return 'excluded',depth
        seen.update(layer)
    return 'depth',depth


def classify(x):
    return tuple(len(r) for r in x[2:-1].split("00"))


def run():
    for m in (4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,32,48,80,128):
        print('unconstrained right, black prefix length', m,test('00'+'1'*m,False))
    candidates=set(entrances())
    print('candidates',len(candidates))
    limits=Counter()
    shapes=Counter()
    samples=Counter()
    for x in sorted(candidates,key=lambda s:(len(s),s)):
        result,depth=test(x)
        limits[result,depth]+=1
        runs=classify(x)
        shapes['ring' if set(runs)=={6} else 'one' if len(runs)==1 else 'mixed',result]+=1
        if (len(x)<=52 or result!='excluded') and samples[result]<15:
            print('row',len(x)-1,runs,result,depth)
            samples[result]+=1
    print('shapes',shapes)
    print('depths',limits)


if __name__=='__main__':
    run()
