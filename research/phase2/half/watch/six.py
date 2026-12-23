"""A one-word certificate. Standard Python 3.10+, no optimiser needed."""
from pathlib import Path
import sys
if not __debug__:raise SystemExit('assertions required')

def build():
    # Last twelve bits of the older row in each state, newest in bit 0.
    def step(s,b):
        x=2*s+b
        r=x%4096
        penalty=3+15*(x%8==1)
        score=0
        for _ in range(6):
            x=(x>>2)^((x>>1)|x)
            score+=2*(x&1)-1
        return r,5*score-penalty,score
    edge=[[step(s,b) for b in range(2)] for s in range(4096)]
    def end(s):
        v,c,_=edge[s][1]
        for _ in range(12):
            v,_,a=edge[v][0]
            c+=5*a
        return c+5*30
    tail=[end(s) for s in range(4096)]
    v=tail.copy()
    for i in range(4097):
        u=[max(v[s],max(cost+v[r] for r,cost,_ in edge[s])) for s in range(4096)]
        if u==v: break
        v=u
    else:raise AssertionError('positive cycle')
    assert all(v[s]>=tail[s] and all(v[s]>=p+v[r] for r,p,_ in edge[s]) for s in range(4096))
    print('4096 end inequalities and 8192 transitions, iterations',i)
    print('constant for unrestricted west',max(v),'west ending 00',max(v[::4]),'all-white west',v[0])
    assert (max(v),max(v[::4]),v[0])==(91,72,68)
    return max(v[::4])

def runs(x,w):
    # Low bit at the west, two zero inputs immediately before the suffix.
    return (x&~(x<<1)&~(x<<2)&((1<<w)-1)).bit_count()

def limits():
    def score(word):
        return 2*word.count('1')-len(word)
    for s,c in [('00011010101101001101',2),('00111',1)]:
        assert (s+s[:2]).count('001')==c
        y=s
        total=0
        for _ in range(6):
            p=y[-1]+y+y[0]
            y=''.join(str((30>>int(p[j:j+3],2))&1) for j in range(len(y)))
            total+=score(y)
        assert 5*total==3*len(s)+15*c
        print('supporting ring',s,'001',c,'signed',total)
    for west,x,e in [('010111111101','01000111',91),('000001001000','010101101001101000111',72),
                     ('000000000000','11110101000111',68)]:
        y=west+x
        total=0
        for _ in range(6):
            p='00'+y+'00'
            y=''.join(str((30>>int(p[j:j+3],2))&1) for j in range(len(y)+2))
            total+=score(y[len(west):])
        g=(west[-2:]+x).count('001')
        assert 5*total-3*len(x)-15*g==e
        print('boundary witness',west,x,'constant',e)

if __name__=='__main__':
    limits()
    B=build()
    w=20859300
    five=156*(w+14+12)+5*156*155
    need=3274975542-five
    least=(5*need-3*w-B+14)//15
    print('remaining 780 upper bound',five,'first six needed',need,'001 required',least)
    y=int.from_bytes(Path(sys.argv[1]).read_bytes(),'little')
    x=y>>12695131
    assert x.bit_length()==w and (y>>(12695131-2))&3==0
    g=runs(x,w)
    assert g==('00'+format(x,'0%db'%w)[::-1]).count('001')
    print('actual 001',g,'shortfall',least-g,'six-row cap',(3*w+15*g+B)//5,'final ceiling',(3*w+15*g+B)//5-need)
