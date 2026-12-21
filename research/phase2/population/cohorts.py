"""Predict fixed-site deaths at birth from western stripes. Check every later death."""
from collections import Counter
from sys import argv
import numpy as np


def cohort(path,n):
    census=np.fromfile(path,'<u4').reshape(-1,4).astype('i8')
    a=1
    schedule=Counter({2:1<<2})  # founder dies at site 0 on row 2
    west,east=Counter(),Counter()
    best=[];maximum=0
    for t in range(1,n+1):
        y=(a<<2)^((a<<1)|a)
        assert ((a<<1)&~y)==schedule.pop(t,0)
        mask=y&~(a<<1)
        assert mask.bit_count()==census[t-1,0]-census[t-1,1]
        m=1
        while mask:
            prev=y<<m
            fail=mask & (prev if m%2 else ~prev)
            if fail:
                if m>maximum:
                    maximum=m
                    best=[]
                if m==maximum:
                    best.append((t,(fail&-fail).bit_length()-1-t,t+m))
                west[m]+=(fail&(a<<2)).bit_count() # W, 100
                east[m]+=(fail&a).bit_count()     # E, 001
                assert not (schedule[t+m] & (fail<<m))
                schedule[t+m]|=fail<<m
            mask^=fail
            m+=1
        a=y
    # Follow through the last forecast, ignoring younger births.
    follow=max(schedule,default=n)-n
    cohort_mask=a
    for t in range(n+1,n+follow+1):
        y=(a<<2)^((a<<1)|a)
        assert ((cohort_mask<<1)&~y)==schedule.pop(t,0)
        cohort_mask=(cohort_mask<<1)&y
        a=y
    assert not schedule and not cohort_mask
    total=sum(west.values())+sum(east.values())
    assert total==int((census[:n,0]-census[:n,1]).sum())
    twins=int(census[:n,3].sum())
    assert sum(v for k,v in east.items() if k>=3)==twins
    print('birth ticks 1..',n,'extra follow-up',follow,'total births',total,'twin pairs',twins)
    print('mean',f'{sum(k*(west[k]+east[k]) for k in range(1,maximum+1))/total:.9f}')
    print('longest',maximum,'(tick,site,death) first per row',best[:5])
    print('life W E total share fair')
    for k in range(1,maximum+1):
        v=west[k]+east[k]
        print(k,west[k],east[k],v,f'{v/total:.10g}',f'{2**(-k):.10g}')


if __name__=='__main__':
    if not __debug__: raise SystemExit('Run without -O')
    cohort(argv[1],16384)
