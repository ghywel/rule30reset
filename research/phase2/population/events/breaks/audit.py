"""Word census cross-checks, eastern dates and additional seed examples."""
from collections import Counter
from pathlib import Path
import csv
import sys

from doubles import replay
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from words import bits, scan, life


def check_certificates(path):
    forms = {}
    with open(path) as f:
        for w,n,cat,left,right in list(csv.reader(f))[1:]:
            shape = life(w)
            for site,code in [('W',left),('E',right)]:
                if code.startswith('0x'):
                    # Compute a full row satisfying the trace, and check its real shrinking cone.
                    dates = replay(shape, int(code,16), side=site)
                    assert not dates
            assert ('W' in cat) == (not left.startswith('0x'))
            assert ('E' in cat) == (not right.startswith('0x'))
            forms[w] = int(n)
    return forms


def report(s, b, n):
    return tuple(i for i in range(n) if s[b+i-1:b+i+1]=='00')


def decode(c,flags):
    # c=00w0. Return E from the second white onwards, W through last death.
    east = [int(-1 not in flags)]
    for k in range(len(c)-3):
        east.append(int(k not in flags and not (int(c[k+1]) and east[-1])))
    west = [int(v) ^ (int(u) | e) for u,v,e in zip(c[1:],c[2:],east)]
    return ''.join(map(str,west)),''.join(map(str,east))


def main(raw, path):
    forms = check_certificates(path)
    strip = Path(raw).read_bytes()
    l,c,r = (bits(strip,i) for i in [-1,0,1])
    words = scan(c)[1:]
    assert Counter(w for t,w in words)==forms
    print('All positive witnesses reproduced as two-sided rows')
    first = {}
    for t,w in words:
        n=len(w)
        e = tuple(i-1 for i in report(r,t-1,n+1))
        west, east = decode('00'+w+'0',e)
        assert l[t-1:t+n] == west and r[t-1:t+n] == east
        if w=='110':
            first.setdefault((tuple(i for i in e if i>=0),-1 in e, report(l,t,n)), t)
    print('Exact recovery of W and E on',len(words),'complete words excluding genesis')
    for key,t in sorted(first.items()):
        print('110, east empty offsets / extra report / west empty offsets / first start', *key,t)
    for j,t in [(0,652708),(-1,632906),(7,664053)]:
        s=bits(strip,j)[t:t+21]
        assert s[1:]=='0'+'110'*6+'0'
        print('Six doubles',j,t,s,'W empty offsets from first birth',report(bits(strip,j-1),t+2,18))
    for t in [148036,387793,367757,33406]:
        print(t,' '.join(''.join(b) for b in zip(l[t:t+12],c[t:t+12],r[t:t+12])))


if __name__=='__main__':
    main(*sys.argv[1:])
