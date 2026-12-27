import sys,time
L=open('leaves.txt').read().split(); H=int(L[0]); rows=[int(s[::-1],2) for s in L[1:]]; K=len(rows); Q=192; G=193; SEG=15
lanes=lambda f: sum(f(i)<<(G*i) for i in range(K))
FULL=lanes(lambda i:(1<<Q)-1); LOW=lanes(lambda i:1); HIGH=FULL^LOW; GUARD=lanes(lambda i:1<<Q)
lane=lambda W,i:(W>>(G*i))&((1<<Q)-1)
rl=lambda W:((W<<1)&HIGH)|((W>>(Q-1))&LOW)
rr=lambda W:((W&HIGH)>>1)|((W&LOW)<<(Q-1))
full=lambda m:((m+FULL)&GUARD)==GUARD
def slow(Y,X,stat,h):
    z=X&(rl(X)^FULL); nr=rr(X)^FULL; acc=0
    for n in range(1,35):
        if n%3==1: acc|=z&nr
        z=X&rl(z)
    if full(acc): stat['block']+=1; return True
    A,B=X,Y; sh=[]
    k=0
    for p in (3,6,12,24,48,96):
        while k<p: A,B=rl(A),rl(B); k+=1
        sh.append((A,B))
    for i in range(K):
        if lane(acc,i): continue
        x,y=lane(X,i),lane(Y,i)
        if any(lane(A,i)==x and lane(B,i)!=y for A,B in sh): stat['double'].add(h); continue
        if any(lane(X,j)==x and lane(Y,j)!=y for j in range(K)): stat['split'].add(h); continue
        return False
    return True
Y=lanes(lambda i:rows[i]); S=[Y]; t=time.time(); stat={'fast':0,'block':0,'double':set(),'split':set()}
for d in range(H-1):
    w,e=rl(Y),rr(Y); X=w^(Y|e)
    if full(X&~(rl(X)|rr(X))): stat['fast']+=1
    elif not slow(Y,X,stat,H-1-d): print('uncovered at depth',H-1-d); break
    Y=X
    if (d+1)%(1<<SEG)==0: S.append(Y)
print('lanes',K,'depth',H,'segments',len(S)-1,'fast',stat['fast'],'block',stat['block'],'doublings at',sorted(stat['double'])[:12],len(stat['double']),'splits',len(stat['split']),'%.0fs'%(time.time()-t))
print('depth 1 lanes', {bin(lane(Y,i))[2:].zfill(192)[-6:] for i in range(K)}, all(lane(Y,i) in [sum(((b%3)==c)<<b for b in range(192)) for c in range(3)] for i in range(K)))
import pickle; pickle.dump((K,H,S),open('pack.pkl','wb'))
