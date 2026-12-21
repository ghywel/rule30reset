"""Read after regenerating shortest/table.txt with prefix.py 60 --table.
Independently replay the lower witnesses using a shrinking row and the rule number.
"""
from pathlib import Path

def tick(row):
    assert len(row) >= 3
    return [1]+[(30 >> (4*l+2*c+r)) & 1 for l,c,r in zip(row,row[1:],row[2:])]

def check(table):
    lines=table.read_text().splitlines()[1:]
    assert len(lines)==30
    max_h=0
    lo=hi=8
    margins=[]
    for m,line in enumerate(lines,1):
        span,lower,upper,low,high,x=line.split()
        assert span==f'{2*m-1}-{2*m}'
        L,U=int(lower),int(upper)
        assert L<=U<=min(9*m,(108*m+61)//13)
        east=int(x,16)
        # All bits in the backward cone, nearest first. A black drive at 0.
        row=[1]+[(east>>i)&1 for i in range(2*m+L-1)]
        for _ in range(L-1): row=tick(row)
        assert len(row)==2*m+1 and row[1:]!=[0,1]*m
        if m==1:
            assert L==U==9
        else:
            assert L-max_h>=6
            deadline=L-2*(m-1)
            margins.append((deadline-hi,m))
            lo=max(lo,deadline)
            hi=max(hi,U-2*(m-1))
        assert (lo,hi)==(int(low),int(high))
        max_h=U
    assert min(margins)==(4,21)
    print('All 30 witnesses and prefix intervals agree.')
    print('Smallest margin over the entire earlier maximum',min(margins)[0])
    print('Attained at m', [m for margin,m in margins if margin==4])

if __name__=='__main__':
    check(Path(__file__).resolve().parents[2]/'shortest/table.txt')
