"""River of equal-foot pairs, exact rational split. Run from this directory."""
from fractions import Fraction
import re,sys
from pathlib import Path
raw=Path('../../population/displacements/nullray19.txt').read_text()
fair={int(k):Fraction(int(c),2**int(p)) for k,c,p in
      re.findall(r'k=\s*(\d+)\s+c=(-?\d+)/2\^(\d+)',raw)}
assert sorted(fair)==list(range(1,20))
lines=Path(sys.argv[1]).read_text().splitlines()
n,L=map(int,lines[1].split()[1::2])
p=64
s=expected=Fraction(1)
differences=[]
for k,line in enumerate(lines[2:-1],1):
    j,x,y=map(int,line.split())
    assert j==k and y==p*(n//L)*(L-2*k)
    corr=Fraction(x,y)
    s+=2*Fraction(x,p*n)
    expected+=2*fair[k]*Fraction(L-2*k,L)
    differences.append(abs(corr-fair[k]))
    print(k,'%.8f %.8f'%(fair[k],corr))
full=Fraction(int(lines[-1].split()[-1]),n*p)
print('largest discrepancy',float(max(differences)))
for name,r in [('all pairs',full),('observed rays',s),('fair rays',expected),('remaining pairs',full-s)]:
    print(name,r,float(r))
