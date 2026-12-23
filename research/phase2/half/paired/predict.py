"""Predict the final relationship using only the two rows at a checkpoint.
Assumptions: permanent white at the bridge, differences confined to m cells
on its west, eventual agreement there. East of the child is immaterial.
"""
from readout import scan,example,continuations
from founders import F,ref,step

# Least q samples determined by readout.py. Odd slots alone determine them.
H=[0,0,0,0,0,2,2,2,3,4,5,6,11,11,17,18,20,21,24,24,27,28]
def tap(q,j):
    # P_(2j+1) on the observed slice reconstructed from the q samples.
    a,b=0,q
    for _ in range(2*j):
        a,b=b,(a>>1)^(a|b)
    return b&1

def decode(taps):
    q=0
    for j,obs in enumerate(taps):
        # The last bit enters with coefficient one.
        q|=(obs^tap(q,j))<<j
    return q

def observe(x,n):
    return [(x>>(F-1-2*i))&1 for i in range(n)]

def predict(m,x,y,child_difference,table):
    n=H[m]
    assert len(x)==len(y)==n
    if n==0:return child_difference
    a,b=decode(x),decode(y)
    k=(m+1)//2
    skip=max(0,n-k)
    before=((a^b)&((1<<skip)-1)).bit_count()%2
    if n>=k:
        mask=table[(a>>skip)*(1<<k)+(b>>skip)]
    else:
        keep=((1<<k)+1)*((1<<n)-1)
        mask=0
        for state,v in table.items():
            if state&keep==(a<<k)+b:mask|=v
    if mask not in [1,2]:raise ValueError('No unique forecast under the stated assumptions')
    return child_difference^before^(mask-1)

def swap():
    # The two words of the Part IV review. First row after the last reset.
    a,b=[(ref[13]&((1<<53185)-1))|int(s[::-1],2)<<53185
         for s in ['101110100111111111001','101110101011111111001']]
    assert (a^b)==3<<53193
    for t in range(6):
        assert ((a^b)>>(F-2))==0 and ((a>>F)&1)==t%2
        a,b=step(a),step(b)
    assert (a^b)&((1<<(F-10))-1)==0 and (a^b)>>(F+1)==0
    taps=[observe(r,5) for r in (a,b)]
    print('Tick 6. Distances 1 3 5 7 9, nearest first', *[''.join(map(str,t)) for t in taps])
    table,_=scan(10,True)
    answer=predict(10,*taps,0,table)
    options=continuations(decode(taps[0]),decode(taps[1]),10)
    assert options=={'1011011'}
    print('Predicted pulse sequence',options.pop())
    print('Predicted permanent child difference',answer)
    assert answer==1
    changed=[]
    for t in range(6,46):
        assert ((a|b)>>F)&1==0
        if (a^b)>>(F-1)&1:changed.append(t)
        if t==30:late=(a,b)
        a,b=step(a),step(b)
    assert late==(a,b) and a^b==1<<(F+1)
    assert changed==[6,8,9,11,12]
    print('Forward check. Paired differences at',changed,'and f+1 alone differs thereafter')

def tight():
    # Two possible pairs of histories at m=21 with identical observations
    # at distances 1..54. Compare actual t=0 slices, then the prediction.
    worlds=[]
    table,_=scan(21,True)
    for parity,pair in enumerate(example()):
        rows=[]
        for q in pair:
            # Extend each member by zeros to a common length, then use a
            # genuine period-16 continuation. Peel columns from the east.
            T=48
            word=int(q[::-1],2)
            mask=(1<<T)-1
            a,b=0,word
            x=0
            for j in range(1,F+1):
                x|=(b&1)<<(F-j)
                a,b=b,((a>>1)|(((ref[0]>>(F-j+1))&1)<<(T-1)))^(a|b)
            assert x&1
            y=x
            for t in range(T):
                assert (y>>F)&1==0 and ((y>>(F-1))&1)==(word>>t&1)
                y=step(y)
            assert (y^ref[0])&((1<<(F+1))-1)==0
            rows.append((x,y))
        (u,a),(v,b)=rows
        assert (a^b)==parity<<(F+1)
        assert ((u^v)&((1<<(F-21))-1))==0
        aobs,bobs=observe(u,28),observe(v,28)
        assert predict(21,aobs,bobs,0,table)==parity
        first,second=decode(aobs),decode(bobs)
        # 17 known leading ticks, and the unique remaining pulse word
        # from the 11-bit state at tick 17.
        extra=continuations(first>>17,second>>17,21)
        assert len(extra)==1
        forecast=(first^second)%2**17 + (int(extra.pop()[::-1] or '0',2)<<17)
        assert forecast == int(pair[0][::-1],2)^int(pair[1][::-1],2)
        worlds.append((u,v))
        print('m=21',parity,*pair)
    shared=[F-(a^b).bit_length() for a,b in zip(*worlds)]
    assert min(shared)==54
    print('Across the two possible outcomes, identical western sites',shared)

if __name__=='__main__':
    for m in range(1,22):assert scan(m)[1]==H[m]
    swap()
    tight()
