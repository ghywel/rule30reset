"""claudeM5: false two-phase histories in the frame that moves with the west edge. Letter j holds the bits (even row, odd row) at slot j.
The true child of slot j is x[j-2]^(x[j-1]|x[j]); its parent cell is x[j-1]. Legal: right wherever the parent is white, no adjacent survivors.
Background 1212... (even row black at one parity, odd row at the other). Which exact error polynomials can a detour have?"""
import time,collections
t0=time.time()
def step(p,q,l,sv):
    """letters p,q,l at j-2,j-1,j; sv=(survivor at j-1 in each phase). returns errors (even->odd, odd->even), new survivors, or None"""
    d=[];s=[]
    for ph in (0,1):
        a,b,c=(p>>ph)&1,(q>>ph)&1,(l>>ph)&1; claim=(l>>(1-ph))&1; true=a^(b|c)
        if claim!=true and not b: return None
        surv=b&claim
        if surv and sv[ph]: return None
        d.append(claim-true); s.append(surv)
    return tuple(d),tuple(s)
# state: p,q,sv. background states
def bgstates():
    out={}
    p,q,sv=1,2,(0,0)
    for i in range(6):
        l=1 if q==2 else 2
        r=step(p,q,l,sv); assert r and r[0]==(0,0),r
        p,q,sv=q,l,r[1]; out[(p,q)]=(p,q,sv)
    return out
bg=bgstates(); print('background states',bg)
# enumerate detours by breadth: error word relative to the start; allow at most E errors
def detours(start,maxlen,maxerr):
    cur={(bg[start],()):''}; found={}
    for j in range(maxlen):
        nxt={}
        for (st,err),w in cur.items():
            for l in range(4):
                r=step(st[0],st[1],l,st[2])
                if r is None: continue
                e=err+tuple((j,ph,r[0][ph]) for ph in (0,1) if r[0][ph])
                if len(e)>maxerr: continue
                if err==() and e==() and (l==(1 if st[1]==2 else 2)) : continue   # wait at the start is a translate
                ns=((st[1],l,r[1]),e)
                if ns not in nxt: nxt[ns]=w+str(l)
        cur=nxt
        for (st,e),w in cur.items():
            if e and st[:2] in bg and st==bg[st[:2]]:
                same=(st[1]==start[1])==((j+1)%2==0)
                j0=min(x[0] for x in e); key=tuple((a-j0,ph,v) for a,ph,v in e)
                found.setdefault((key,same),(w,j0))
    return found

import sys
F={}
for s in bg:
    for k,v in detours(s,int(sys.argv[1]),int(sys.argv[2])).items(): F.setdefault(k,(s,)+v)
neg=lambda k:tuple((a,ph,-v) for a,ph,v in k)
print('length',sys.argv[1],'errors',sys.argv[2],'detours',len(F),round(time.time()-t0,1),'s')
for keep in (True,False):
    P=[k for (k,sm) in F if sm==keep and (neg(k),sm) in F]
    print(' orientation kept' if keep else ' orientation flipped','with exact negative',len(P))
    for k in sorted(P,key=lambda z:(len(z),max(a for a,_,_ in z)))[:4]: print('  ',k,F[(k,keep)],'| negative',F[(neg(k),keep)])
masses=collections.Counter((sum(v for a,ph,v in k if ph==0),sum(v for a,ph,v in k if ph==1),sm) for k,sm in F); print(' masses (even step, odd step, kept):',sorted(masses.items())[:14])
print(' sign of the westernmost error:',collections.Counter(min(k)[2] if sum(a==0 for a,_,_ in k)==1 else 'two' for k,_ in F),'easternmost:',collections.Counter(max(k)[2] for k,_ in F))
def stepall():
    # from the background, every legal letter that is not the background letter
    for (p,q),st in bg.items():
        print(' after',p,q,[(l,step(p,q,l,st[2])[0]) for l in range(4) if step(p,q,l,st[2])],end=' ')
    print()
stepall()
