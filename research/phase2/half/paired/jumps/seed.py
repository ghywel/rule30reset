"""Recover all one-step origins at the two R404 checkpoints and on their approaches."""
from check import step,bit

def front(v):
    assert v
    return (v&-v).bit_length()-1

def origins(x,targ,E):
    # The alternative output agrees below E and flips at E.
    # For each of the three terminal pairs, solve back until agreement
    # on a pair, or all the way to the pinned tip. Ignore all cells above E.
    assert E>=2 and x&1
    ans=set()
    top=1-bit(targ,E)
    for a,b in ((0,0),(1,0),(1-top,1)): # sites E−2, E−1
        e=E
        u,v=a,b
        i=E-2
        while True:
            if v!=bit(x,i+1):e=i+1
            if u!=bit(x,i):e=i
            if u==bit(x,i) and v==bit(x,i+1):
                ans.add(e)
                break
            if i==0:
                if u==1 and (u|v)==bit(targ,1):ans.add(e)
                break
            i-=1
            u,v=bit(targ,i+2)^(u|v),u
    return ans

def checkpoint(f,B,T):
    w=[0]*(f+1)
    w[f-1]=B
    for i in range(f-2,-1,-1):
        a=w[i+2]
        w[i]=((a>>1)|((a&1)<<15))^(a|w[i+1])
    ref=[int(''.join(str(bit(a,i)) for a in reversed(w)),2) for i in range(16)]
    mask=(1<<(f+1))-1
    assert w[0]==65535 and w[f-2]==B
    for i in range(16):assert step(ref[i])&mask==ref[(i+1)%16]
    seed=1
    E=front(ref[0]^seed)
    counts=[0]*4
    jumps=[0]*4
    trail=[]
    rates=[0]*4
    firsts=[]
    latest=None
    forced=0
    longer=[]
    for t in range(1,T+1):
        x,targ=ref[(t-1)%16],ref[t%16]
        seed=step(seed)&mask
        old=E
        E=front(targ^seed)
        opts=origins(x,targ,E)
        assert old in opts
        assert opts==fast(x,targ,E)
        counts[len(opts)]+=1
        if E>=6 and (x>>(E-6))&63==35:
            assert opts=={E-5}
            forced+=1
        if len(opts)==1:
            if E-old>5:longer.append((t,old,E,E-old))
            latest=(t,old,E,E-old)
            if len(firsts)<5:firsts.append(latest)
        if E>old:jumps[len(opts)]+=1
        if E>=old+2:rates[len(opts)]+=1
        if t>T-8:trail.append((t,old,E,sorted(opts)))
    assert E==f-3
    print('fork',f,'checkpoint',T,'origins count 1,2,3',counts[1:],'positive jump',jumps[1:],'jump >=2',rates[1:])
    print('unique origins, first five and last (tick, from, to, jump)',firsts,latest)
    print('forced five by 110001',forced,'unique jumps >5',len(longer),'longest',max(longer,key=lambda v:v[3]))
    print('tick, from, to, possible origins')
    for row in trail:print(*row)

# Descriptions read x(E-2), x(E-1), x(E) west to east. E is a stall,
# U a unit jump, D the last zero and R the last eligible completed run.
TABLE = {
    '000': ('ER','EDR','EDR'), '100': ('EUR','EUD','EUR'),
    '010': ('DR','R','DR'), '110': ('UDR','UDR','UR'),
    '001': ('ER','ED','ER'), '101': ('EDR','EDR','ER'),
    '011': ('DR','R','DR'), '111': ('UDR','UDR','UR')
}

def fast(x,z,E):
    assert E>=2
    a=''.join(str(bit(x,i)) for i in range(E-2,E+1))
    sites={'E':E,'U':E-1}
    whites=(~z)&((1<<E)-1)
    d=whites.bit_length()-1
    if d>=2:
        sites['D']=d-1
        j=d
        while j>=2:
            whites^=1<<j
            i=whites.bit_length()-1
            if i>=2 and (j-i-1)%3==1:
                sites['R']=i-1
                break
            j=i
    return {sites[k] for k in TABLE[a][(E-1-d)%3] if k in sites}

if __name__=='__main__':
    checkpoint(53207,0x28c3,71109)
    checkpoint(58286,0x6f74,77905)
