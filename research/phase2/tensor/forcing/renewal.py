"""Two loops from R285, with a new infinite choice sequence. No packages."""
from itertools import combinations

H='111111221111112'
A='21111112'
B='0220111122111111221111112'
def step(x,c):
    return ((x<<1)|c)^(x|(x>>1))

def table():
    # Exact possible current E after any eastern launch and a specified history.
    def test(hist):
        possible=set()
        for east in range(1<<16):
            x=east
            for sym in hist:
                if sym!='2' and (x&1)!=int(sym):break
                x=step(x,sym=='2')
            else:
                possible.add(x&1)
        return possible
    cache={}
    for w in (A,B):
        h=H
        for b in w:
            if b!='2':
                if h not in cache:cache[h]=test(h)
                assert cache[h]=={int(b)}
            h=h[1:]+b
        assert h==H
        c=''.join(str(int(i=='2')) for i in H+w)
        assert '111' not in c and '0000000' not in c
    print('Verified',len(cache),'white contexts over all 65536 eastern launches each.')

def main(n):
    assert len(H)==15 and len(A+B)==33
    table()
    z=H+''.join((A+B,B+A)[bin(i).count('1')%2] for i in range(n))
    c=[int(i=='2') for i in z]
    e=1
    for s in H:
        if s!='2': assert (e&1)==int(s)
        e=step(e,s=='2')
    # Reconstruct the finite initial west for one long check.
    h=len(c)-1
    e=1
    right=0
    for i,b in enumerate(c):
        right|=(e&1)<<i
        e=step(e,b)
    mid=sum(b<<i for i,b in enumerate(c))
    row=(2+c[0])<<h
    for j in range(h):
        right,mid=mid,(mid>>1)^(mid|right)
        row|=(mid&1)<<(h-j-1)
    # Independent verification with an undriven whole-line evolution.
    west=[]
    for i,sym in enumerate(z):
        assert row>>h&1==c[i]
        if not c[i]:assert row>>(h+1)&1==int(sym)
        west.append(row>>(h-1)&1)
        row=(row<<1)^(row|(row>>1))
    starts=range(12,12+33*(n//4),33)
    for a,b in combinations(starts,2):
        i=0
        while c[a+i]==c[b+i]:i+=1
        assert i%33==3 and c[a+i-3:a+i]==[0,0,1]
        assert west[a:a+i-1]==west[b:b+i-1] and west[a+i-1]!=west[b+i-1]
    print('Checked',h+1,'rows,',len(starts),'aligned starts,',len(starts)*(len(starts)-1)//2,'pairs.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    main(256)
