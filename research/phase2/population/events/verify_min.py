"""Independent lower bound check via Z3 on an ordinary, two-sided Rule 30 cone."""
from pathlib import Path
from z3 import Bool, BoolVal, Xor, Or, Not, And, PbLe, Solver, unsat
from words import bits, scan
import sys

def check(w,m):
    # Row zero corresponds to b-2. Row len(w)+2 is the trailing Empty.
    n=len(w)+2
    row=[Bool('s%d'%i) for i in range(2*n+1)]
    s=Solver()
    s.set(timeout=60000)
    l=[];r=[]
    for t,v in enumerate('00'+w+'0'):
        j=n-t
        s.add(row[j]==BoolVal(v=='1'))
        if j:
            l.append(row[j-1]); r.append(row[j+1])
            row=[Xor(a,Or(b,d)) for a,b,d in zip(row,row[1:],row[2:])]
    hits=[Or(And(Not(l[k]),Not(l[k-1])),And(Not(r[k]),Not(r[k-1]))) for k in range(2,n)]
    s.add(PbLe([(z,1) for z in hits],m-1))
    return s.check()

if __name__=='__main__':
    a=dict(scan(bits(Path(sys.argv[1]).read_bytes(),0)))
    for line in Path('pressure.txt').read_text().splitlines():
        t=int(line.split()[0]);m=int(line.split('minimum ')[1].split()[0])
        if not m: continue
        status=check(a[t],m)
        print(t,'below',m,status,flush=True)
        assert status==unsat
