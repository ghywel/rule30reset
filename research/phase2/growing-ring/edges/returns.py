# returns.py : beside a clock of 8 ticks, can the 19 cells strictly west of it come back after 4 ticks? Two random right halves a word run until
# what the clock sees repeats, and the columns to the west follow from the rule. Compare Rule30WesternPhaseReturns.western_return_divisor in the kit,
# which allows lag 4 beside 00000101, 00011101, 00011111, 00100101, 00111101 and only lag 8 beside the rest of this list.
import random
random.seed(7); K,T=30,4000
for s in ("00000101","00011101","00011111","00111101","00111111","00000001","00000011","01111111"):
    w=[int(c) for c in s]; out=[]
    for _ in range(2):
        row=[random.getrandbits(1) for _ in range(K)]; h=[]
        for t in range(T):
            h.append(row[0]); ext=row+[random.getrandbits(1)]; old=[w[t%8]]+row
            row=[old[i]^(ext[i]|ext[i+1]) for i in range(K)]
        h=h[-400:]; assert all(w[i%8] or h[i]==h[i%8] for i in range(400)),s
        a,b,W=w,h[:8],[]
        for _ in range(60):
            x=[a[(t+1)%8]^(a[t]|b[t]) for t in range(8)]; W.append(x); a,b=x,a
        for x,y,z in zip(W[1:],W,[w]+W): assert all(y[(t+1)%8]==x[t]^(y[t]|z[t]) for t in range(8))
        ph=[t for t in range(8) if all(x[t]==x[(t+4)%8] for x in W[:19])]
        out.append((ph,next(j+1 for j in range(60) if all(x[t]==x[(t+4)%8] for x in W[j:] for t in range(8)))))
    assert out[0]==out[1]; ph,j=out[0]
    print(s,f"19 cells return after 4 ticks at phases {ph}" if ph else "no return of 19 cells after 4 ticks",f"; every column from {j} on repeats every 4 ticks")
