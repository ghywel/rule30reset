"""Event pieces, spatial patterns and short witnesses. Python 3.10+."""
from collections import Counter
from itertools import product
import re
from pathlib import Path
from words import bits, scan, life, starts, text
import sys

def rule(x):
    return (x<<1)^(x|(x>>1))

def forced(x,b):
    return rule(x)^b

def physical(w,y):
    # Given centre w and strict east y (nearest at bit 0), reconstruct a finite west.
    rows=[(int(w[0])|(y<<1))]
    for a in w[1:]:
        rows.append((rule(rows[-1])&~1)|int(a))
    out=rows[0]
    for k in range(len(w)-1):
        rows=[(a<<1)|((b^(a|(a>>1)))&1) for a,b in zip(rows,rows[1:])]
        out=rows[0]
    return out,len(w)-1

def read(x,j,n):
    z=''
    for _ in range(n):
        z+=str((x>>j)&1)
        x=rule(x)
    return z

def flanked(a):
    return all(k in (1,2) for k in a) and all(k!=h for k,h in zip(a,a[1:-1])) and a[-2:]!=(2,2)

def allowed(k):
    for p in (1,2):
        a=tuple(1+(i+p-1)%2 for i in range(k))
        yield a
        if k>=2 and a[-1]==2: yield a[:-1]+(1,)

def launch(a):
    # Sparse precursor with one black in five. Centre and both neighbours initially white.
    # 001 at t=1 needs a black two sites east at t=0, 100 a black two west.
    w=''.join('1'*k+'0' for k in a)
    n=len(w)
    y=sum(1<<(j-1) for j in range(1,n+3) if j%5==(2 if a[0]==1 else 3))
    x,j=physical('00'+w+'0',y)
    u,v,z=(read(x,j+d,n+3) for d in [-1,0,1])
    assert v=='00'+w+'0' and '00' not in u[1:-1] and '00' not in z[1:-1]
    return x,j

def context(w,prior):
    # Centre ... prior, 0, w. Enumerate all len(w)+2 relevant eastern bits.
    d=Counter()
    for y in range(1<<(len(w)+2)):
        e=forced(forced(y,int(prior)),0)
        s=''
        for v in w:
            s+=str(e&1)
            e=forced(e,int(v))
        d[s]+=1
    return d

def pieces(n):
    if n==0: yield ''
    for i in range(1,n):
        for q in pieces(n-i-1): yield '1'*i+'0'+q

def boundaries(l,c,r,ws):
    print("length, pieces, distinguishing east strings summed over pieces (new word / internal)")
    for n in range(2,12):
        z=[[],[]]
        shapes=list(pieces(n))
        for w in shapes:
            a,b=context(w,'0'),context(w,'1')
            for k,uu in enumerate([a.keys()-b.keys(),b.keys()-a.keys()]):
                for q in sorted(uu):z[k].append((w,q))
        print(n,len(shapes),*map(len,z))
        if n==9:assert z==[[],[('101011010','001001000')]]
        if n==11:assert ('11011101110','10010100100') in z[0]
    for w,e,prior in [('101011010','001001000','1'),('11011101110','10010100100','0')]:
        dates=[t for t in starts(c,w) if t>=2 and r.startswith(e,t)]
        assert all(c[t-2]==prior for t in dates)
        print(w,e,'forces pre-birth bit at -2',prior,dates)
    w='1101110'
    d=context(w,'0')
    h=Counter((l[t:t+7],r[t:t+7]) for t,v in ws if v==w)
    print('west, east, launch count / 512, centre count (including seed start)')
    assert len(d)==len(h)==7
    for e,k in d.most_common():
        u=''.join(str(int(b)^(int(a)|int(r0))) for a,b,r0 in zip(w,w[1:]+'0',e))
        assert h[u,e]
        print(u,e,k,h[u,e])
    print('Opening pieces start at ticks',starts(c,w)[:9])

def east(c,ws):
    x=1
    records=[]
    for k in range(1,1<<22):
        x=(x^((x<<1)|(x<<2)))&((1<<60)-1)
        if k&(k-1)==0:
            first=((x^1)&-(x^1)).bit_length()-1
            records.append((k,first))
            if first<0 or first>=45: break
    print('east shift, first mismatch at age',records)
    for t,w in ws[:6]:
        n=t+len(w)+1
        print(t,w,n,next((k for k,j in records if j<0 or j>=n),'unchecked'))
    # Independent coordinate check of both edge tables from a full physical row.
    X=1<<400
    u=[X]
    for _ in range(400):u.append(rule(u[-1]))
    for k in range(1,300):
        a,b=[''.join(str((u[k+j]>>(400+d))&1) for j in range(35)) for d in (-k,k)]
        assert next(i for i,v in enumerate(a) if v!=c[i])==(3 if k%2 else 8 if k%4 else 18)
        for n,p in [(8,32),(12,64),(19,256),(22,256)]:
            assert (b[:n]==c[:n])==(k%p==0)

def overlap(l,c,r,ws):
    fl=Counter()
    best=(0,0)
    for t,w in ws:
        if t==0:continue
        n=len(w)
        if all('00' not in v[t-1:t+n] for v in (l,r)):
            a=life(w)
            assert flanked(a)
            fl[a]+=1
            best=max(best,(n,t))
    print('words with both sides active',sum(fl.values()),sorted(fl.items()))
    print('longest such word',best)
    for k in range(1,81):
        aa=list(allowed(k))
        assert len(set(aa))==(2 if k==1 else 3)
        for a in aa:launch(a)
    print('constructed 239 fully flanked words, 1 through 80 lives')
    for t in [0,302,4888,16831,252294,551491,741913,978354]:
        print(t,'first discrepancy',next((j for j in range(60) if c[j]!=c[t+j]),None),
              'neighbours from first birth through final death',l[t:t+7],r[t:t+7])
    for v in [(l,c),(c,r),(l,c,r)]:
        flags=''.join('1' if all(q[t-1:t+1]!='00' for q in v) else '0' for t in range(1,len(c)))
        n,t=max((len(x.group()),1+x.start()) for x in re.finditer('1+',flags))
        print('longest active overlap',len(v),n,t,[q[t-1:t+n] for q in v])

def local(c,r):
    # A simultaneous overlap admits exactly these right launches. A start before
    # tick 2 must be checked separately, since the virtual past does not evolve.
    pattern='0011011100'
    possible=[]
    for lag in range(-7,7):
        left=pattern[max(0,lag):]
        right=pattern[max(0,-lag):]
        n=min(len(left),len(right))
        for y in range(1<<(n-1)):
            for i in range(n-1):
                if int(right[i+1])!=(int(left[i])^(int(right[i])|(y&1))):break
                y=forced(y,int(right[i]))
            else:
                possible.append(lag)
                break
    assert possible==[-5]
    print('opening copies with lag in [-7,+6] must have lag -5')
    assert c.startswith(pattern,45544-2) and r.startswith(pattern,45551-2)
    x=1<<25600
    z=['','']
    for t in range(25569):
        for i,b in enumerate([25561,25556]):
            if b-2<=t<=b+7:z[i]+=str((x>>(25640+i))&1)
        x=rule(x)
    assert z==[pattern,pattern]
    print('seed examples at (+40,25561) to (+41,25556) and (0,45544) to (+1,45551)')
    counts=Counter()
    for row in product([0,1],repeat=9):
        t=row
        u=[]
        for k in range(4):
            u.append(''.join(map(str,t[3-k:6-k])))
            t=[a^(b|d) for a,b,d in zip(t,t[1:],t[2:])]
        if all('00' not in ''.join(v) for v in zip(*u)):counts[tuple(u[:2])]+=1
    assert sorted(counts)==list(zip(['001','010','011','100','110','111'],['111','111','110','011','001','100']))
    print('three active transitions out of 512 rows',sum(counts.values()),sorted(counts.items()))

if __name__=='__main__':
    strip=Path(sys.argv[1]).read_bytes()
    l,c,r=[bits(strip,i) for i in (-1,0,1)]
    ws=scan(c)
    east(c,ws)
    boundaries(l,c,r,ws)
    overlap(l,c,r,ws)
    local(c,r)
