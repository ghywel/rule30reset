"""A sharp result for a relaxed checkpoint. All counts are integers.
With no arguments use the saved context and recompute the three futures.
With three arguments additionally check census, retiled census and context.
"""
from pathlib import Path
import sys
from hashlib import sha256
if not __debug__: raise SystemExit('enable assertions')
d=Path(__file__).resolve().parent
n,h,c=16777216,786,12695131
w=2*n+1-c
D=-3274722294
parent_total=10430468
phase=[-229,-627,4393,2045,-8057,2489,5483,-4843,-1861,1689,-2983,-2691,
       -3771,1995,983,555,-5007,1701,295,-3029,3765,-2345,3633,-1343,
       -235,2669,-969,-1213,-3679,1895,1033,-1929]
if len(sys.argv)==4:
    import numpy as np
    a,b=(np.memmap(p,'<u4','r').reshape(-1,4) for p in sys.argv[1:3])
    assert len(a)==len(b)==n and np.all(a[:,0]==b[:,0]) and np.all(a[:,3]==b[:,3])
    assert np.array_equal(a.reshape(-1,512,4)[:,:256,:],b.reshape(-1,512,4)[:,:256,:])
    assert 2*int(a[:,0].sum())-n*n==D and int(a[-1,1])==c
    assert int(a[-1,0]-a[-1,2])==parent_total and int(a[-2,0]-a[-2,2])==10428864
    assert [2*int(x)-c for x in a[-32:,2]]==phase
    print('Second tiling agrees on all populations and centres, and on both strip fields wherever sampled at the same cut.')
    bits=Path(sys.argv[3]).read_text().strip()
else:
    assert len(sys.argv)==1
    bits=(d/'context.bits').read_text().strip()
assert len(bits)==2*(h-1) and set(bits)<=set('01')
print('Context length',len(bits),'SHA256 without newline',sha256(bits.encode()).hexdigest())
def ring(word):
    a=word
    score=0
    for i in range(h):
        score+=2*a.count('1')-len(a)
        y=a[-1]+a+a[0]
        a=''.join(str((30>>int(y[j:j+3],2))&1) for j in range(len(a)))
    return score
assert [ring(x) for x in ['00111','0011','01']]==[h,2,0]
west=[phase[i%32] for i in range(h)]
need=-D-sum(west)
print('width',w,'west',sum(west),'suffix for a tie',need)
def schedule(p,u,a):
    return '00111'*p+'0011'*u+'01'*a
def replay(s):
    length=len(s)
    x=int(bits+s,2)
    mask=(1<<length)-1
    subtotal=0
    running=D
    peak=-10**18
    for i in range(h):
        signed=2*(x&mask).bit_count()-(length+2*i)
        subtotal+=signed
        running+=signed+west[i]
        if i<h-1:
            if i%2: peak=max(peak,running)
            x=x^((x<<1)|(x<<2))
            mask=(mask<<2)|3
    return subtotal,running,peak
def parent_population(s):
    # The last two parent positions at child depth are exterior zeros.
    # Solve to the west, stopping before entering the fixed prefix.
    right=middle=total=0
    for child in reversed(s[2:]):
        left=(child=='1')^(middle|right)
        total+=left
        right,middle=middle,left
    return total
base=schedule(314,393,785)
e=replay(base)[0]
g=h*(h-1)
low=314*h-21*g//5-16*h
assert len(base)==4712 and low==-2357214 and low<=e<=len(base)*h+g
print('base',len(base),'base margin',e,'allowed',low,len(base)*h+g)
for target in [-2,0,2]:
    diff=need+target-e
    assert diff>=0 and diff%2==0
    i,j=divmod(diff//2,h)
    room=w-len(base)-10*i-4*j
    assert room>=0 and room%2==0
    counts=(314+2*i,393+j,785+room//2)
    s=schedule(*counts)
    assert len(s)==w and s[-1]=='1'
    total,final,earlier=replay(s)
    assert total==e+2*h*i+2*j==need+target and final==target and earlier<0
    forced=parent_population(s)
    assert forced!=parent_total
    print('reconstructed parent blacks',forced,'actual',parent_total)
    print('copies',*counts,'suffix lead',total,'earlier even max',earlier,'final',final,flush=True)
