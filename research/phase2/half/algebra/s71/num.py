"""claudeM5 (S71): the six inequalities of Rule30WhiteRunPrices on many starting rows, counted from the definition.
Rows are cut from a wide window that shrinks by one cell a tick at each side, so no cell depends on a boundary."""
import random, sys, time
import numpy as np
def rows(x, N):                      # x: cells of row 0; row n covers cells n .. len-n-1
    out=[x]
    for _ in range(N): a=out[-1]; out.append(a[:-2]^(a[1:-1]|a[2:]))
    return out
def count(R, K, N, pad, word):       # places (n, i) with i<K where word begins, i measured from cell pad of row 0
    m=len(word); tot=0
    for n in range(N):
        r=R[n]; o=pad-n; ok=np.ones(K,bool)
        for k,w in enumerate(word): ok&=(r[o+k:o+k+K]==w)
        tot+=int(ok.sum())
    return tot
def starts(rng, width, quick):
    L=[('white',np.zeros(width,int)),('black',np.ones(width,int)),('altZ',np.arange(width)%2),('seed',(np.arange(width)==width//2).astype(int))]
    for w in ('11100','1001011','00011011001011101','1100000100101000111110110','10010000000001010001011000000100100100'[:38]):
        L.append(('wave '+w,np.array([int(w[i%len(w)]) for i in range(width)])))
    for d in (.02,.1,.3,.5,.7,.9,.98): L.append(('random %.2f'%d,(rng.random(width)<d).astype(int)))
    for g in (5,8,11,17,30,60): L.append(('runs %d'%g,np.concatenate([np.full(rng.integers(1,g+1),b%2) for b in range(width)])[:width]))
    for g in (9,20,45): L.append(('black %d then 100..'%g,np.array([(1 if i%(2*g)<g else int(i%3==0)) for i in range(width)])))
    return L
def main():
    rng=np.random.default_rng(71); worst={}; tests=0; t=time.time()
    for K,N in ((0,5),(1,1),(7,0),(1,60),(60,1),(40,40),(400,30),(30,400),(300,300)):
        pad=N+2; width=K+2*N+120
        for name,x in starts(rng,width,0):
            R=rows(x,N); B=sum(int(R[n][pad-n:pad-n+K].sum()) for n in range(N)); memo={}
            Z=lambda b,m: memo.setdefault((b,m),count(R,K,N,pad,[b]*m))
            ineq=[('five_white_price',K*N,2*B+Z(0,5)+K+3*N),('black_five_price',5*Z(1,5),B+6*K+6*N),('black_seven_price',7*Z(1,7),B+10*K+10*N)]
            for m in (0,1,2,3,5,7,8,12):
                for n in (1,2,3,5,9,14): ineq.append(('white_run_law',2*Z(0,m),(n+1)*(Z(1,m)+Z(0,m+2*n))+3*n*K+(n**3+3*n)*N))
            for r in range(2,16): ineq.append(('white_run_price',14*K*N,(r+29)*B+7*r*Z(0,2*r+1)+31*r*K+(7*r**3+31*r)*N))
            for q,l,h in ineq:
                tests+=1; assert l<=h,(q,name,K,N,l,h)
                if K*N>=16000 and l: worst[q]=max(worst.get(q,(0,)),(round(l/h,4),name,'%dx%d'%(K,N)))
    print(tests,'tests, no exception'); [print('closest to equality:',q,*v) for q,v in worst.items()]
    print('floor for no 2r+1 white cells, 14/(r+29):',{2*r+1:round(14/(r+29),4) for r in (2,3,4,5,6,8,10,20,50,100)})
    print('%.0f s'%(time.time()-t),file=sys.stderr)
main()
