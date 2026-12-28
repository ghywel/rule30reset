"""Lift the two opposite temporal readings by a single site, trim cycles by predecessor counts.
Bit j-3 of each integer is site j.  Keep arbitrary pasts, including constant input."""
import sys
from collections import Counter

def step(x, u, mask):
    r = (x << 3) | (u << 1) | 4
    return (((r << 2) ^ ((r << 1) | r)) >> 3) & mask

def lift(S, w):
    bit = 1 << (w-3)
    mask = 2*bit-1
    S = {(x+i, y+j) for x,y in S for i in (0,bit) for j in (0,bit)}
    while True:
        T = {(step(x,u,mask),step(y,u^1,mask)) for x,y in S for u in (0,1)}
        assert T<=S
        if len(T)==len(S): return S
        S=T

def signs(row):
    runs = row.split('0')
    if any(len(j)%3 == 1 for j in runs[:-1]): return None
    return len(runs[-1])%3, sum(len(j)%3==2 for j in runs[:-1])%2

def word(x,u,w):
    return '0'+str(u)+'1'+format(x,'0%db'%(w-2))[::-1]

def free(x,y,w):
    a,b=word(x,0,w),word(y,1,w)
    s,t=signs(a),signs(b)
    if s and t:
        return a,b,s,t

def run(n):
    S={(0,0)}
    for w in range(3,n+1):
        S=lift(S,w)
        C=Counter()
        for x,y in S:
            q=free(x,y,w)
            if q:
                a,b,s,t=q
                C[(x^y).bit_length()+2,s[0],t[0],s[1]^t[1]]+=1
        print(w,len(S),sum(C.values()), sorted(set(k[0] for k in C))[:8],
              min((k[0] for k in C if k[1]==k[2]),default='-'), flush=True)
        if w in (8,12,n):
            print(sorted(C.items())[:10])
            print(sorted((free(x,y,w),format(x^y,'b')[::-1]) for x,y in S
                 if free(x,y,w) and (x^y).bit_length()<=5)[:8],flush=True)
        if len(S)>350000:break
if __name__=='__main__':run(int(sys.argv[1]))
