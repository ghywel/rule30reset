"""Check selected resume spans against a different label implementation."""
import subprocess,sys
from pathlib import Path
states={}
changes=[]
for line in Path(sys.argv[1]).read_text().splitlines():
    cols=line.split()
    if cols[0]=='resume':states[int(cols[1])]=cols[1:]
    if cols[0]=='lead' and int(cols[1])>=2**30:changes.append(cols[1:])
def replay(w):
    k=max(r for r in states if r<w)
    lines=subprocess.check_output([sys.argv[2],*states[k],str(w)],text=True).splitlines()
    return int(lines[0].split()[1]),lines[1].split()
for lead in changes:
    w=int(lead[0])
    prev,x=replay(w)
    assert x==lead and int(x[-1])*prev<0
    print('width',w,'previous I64',prev,'new I64',x[-1])
end=Path('rays.txt').read_text().splitlines()[0].split()[1:]
assert replay(int(end[0]))[1]==end
print('Ray sample agrees')
