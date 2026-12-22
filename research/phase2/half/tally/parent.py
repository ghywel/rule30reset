"""Hold the last row's population fixed as well as the western strip.
Run with context.bits in this directory. Only the eastern suffix is replaced.
"""
from pathlib import Path
if not __debug__: raise SystemExit("enable assertions")
d=Path(__file__).resolve().parent
h=786
width=20859300
pop=10430468
need=3274975542
bits=(d/'context.bits').read_text().strip()
assert len(bits)==1570 and set(bits)<=set('01')
# West is periodic. Advance 31 steps to recover its last two parent bits.
x=int(bits,2)
for _ in range(31):
    x=(x>>2)^((x>>1)|x)
right,middle=x&1,(x>>1)&1
tail=[right,middle]
for child in reversed(bits):
    left=int(child)^(middle|right)
    tail.append(left)
    right,middle=middle,left
prefix=''.join(map(str,reversed(tail)))
v=int(prefix,2)
assert len(prefix)==2*h and ((v>>2)^((v>>1)|v))%2**1570==int(bits,2)
print('Parent context length',len(prefix),'last two',prefix[-2:])
words=['00111','00001','00101','01']
def score(s):return 2*s.count('1')-len(s)
def ring(s):
    seq=[]
    for _ in range(h):
        p=s[-1]+s+s[0]
        s=''.join(str((30>>int(p[j:j+3],2))&1) for j in range(len(s)))
        seq.append(score(s))
    return sum(seq)
assert [score(s) for s in words]==[1,-3,-1,0]
assert [ring(s) for s in words]==[786,786,784,0]
def build(p,q,r,a):
    return ''.join(t*k for t,k in zip(words,(p,q,r,a)))
def direct(s):
    # Start at the last counted tick. Score only its next h rows.
    x=int(prefix+s,2)
    mask=(1<<len(s))-1
    ans=0
    for i in range(1,h+1):
        x^=(x<<1)|(x<<2)
        mask=(mask<<2)|3
        ans+=2*(x&mask).bit_count()-(len(s)+2*i)
    return ans
base=build(315,315,315,786)
e=direct(base)
delta=2*pop-width-score(base)
assert len(base)==6297 and delta==2581 and e%2==0
print('base length',len(base),'base future margin',e,'additional initial margin',delta)
for target in [-2,0,2]:
    diff=need+target-e
    j=(diff+h-1)//h
    j+=(diff-delta-j)%4
    r=(h*j-diff)//2
    q=(j-2*r-delta)//4
    p=j-q-r
    a=(width-len(base)-5*j)//2
    assert min(p,q,r,a)>=0 and p-3*q-r==delta
    assert h*(p+q)+(h-2)*r==diff
    counts=(315+p,315+q,315+r,786+a)
    s=build(*counts)
    assert len(s)==width and s[-1]=='1' and s.count('1')==pop
    measured=direct(s)
    assert measured==need+target
    # One more backwards census. The prior tick is not free in the true orbit.
    prev=middle=right=0
    for y in reversed(s[2:]):
        left=int(y)^(middle|right)
        prev+=left
        right,middle=middle,left
    assert prev!=10428864
    print('prior suffix blacks required',prev,'observed',10428864)
    print('copies',*counts,'initial blacks',pop,'future lead',measured,'final',target,flush=True)
