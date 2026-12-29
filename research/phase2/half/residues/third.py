"""Enumerate two free intermediate rows in a three-step return."""
from itertools import product
from functools import lru_cache
from math import gcd
from return_test import F,isolated,weights


@lru_cache(None)
def children(x):
    fixed=F(x)&~(x<<1)
    a=x
    out=[]
    while True:
        if not a&(a<<1):
            out.append(fixed|(a<<1))
        if not a:
            return out
        a=(a-1)&x


def census(bits):
    hit={}
    count=0
    for x in range(1,1<<bits,2):
        y=F(x)
        w=F(F(y))
        for u in children(x):
            a=F(u)
            for v in children(u):
                if v==a and u==y or not isolated(v,w):
                    continue
                b=F(v)
                if (b^w)&~(v<<1):
                    continue
                count+=1
                k=tuple(i.bit_count()-j.bit_count() for i,j in [(u,y),(v,a),(w,b)])
                hit.setdefault(k,(x,u,v,w))
    print('through width',bits,'nontrivial',count,'signatures',len(hit))
    for p in sorted(hit):
        if sum(map(abs,p))<=1:
            x,u,v,w=hit[p]
            print(p,(x,u,v,w),weights(F(x),u),weights(F(u),v),weights(F(v),w))
    separators=[a for a in product(range(-6,7),repeat=3) if gcd(*a)==1 and
                all(sum(u*v for u,v in zip(a,b))<=0 for b in hit)]
    print('possible separators through 6',len(separators),sorted(separators,key=lambda z:sum(map(abs,z)))[:6])
    for j in range(3):
        for s in [-1,1]:
            t=[0,0,0]
            t[j]=s
            a=next((a for a in hit if tuple(x-y for x,y in zip(t,a)) in hit),None)
            if a is not None:
                b=tuple(x-y for x,y in zip(t,a))
                print('pair',t,a,b,hit[a],hit[b])


if __name__=='__main__':
    census(11)
