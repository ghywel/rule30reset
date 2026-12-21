"""Print the bits underlying the comparison. Each trace includes a guard on both sides."""
from pathlib import Path
import json
from words import bits, scan
import sys

def examples(data):
    a={}
    for name,k in [('edge',[-4,-2,-1,0,32,64,256]), ('return',[0,302,4888,16831,551491,741913,978354])]:
        rows={}
        if name=='edge':
            state=1<<320
            history=[]
            for _ in range(300):
                history.append(state)
                state=(state<<1)^(state|(state>>1))
            for j in k:
                rows[str(j)]='0'+''.join(str((history[abs(j)+i]>>(320+j))&1) for i in range(23))
        else:
            c=bits(data,0)
            for j in k:rows[str(j)]=('0'+c)[j:j+24]
        a[name]=[rows[str(i)] for i in k]
    l,c,r=[bits(data,j) for j in [-1,0,1]]
    for b,w in scan(c):
        if b in [0,203,302,646,1225,11577,54712,589060,731765,834088,410986,872539,652710,113274]:
            a[str(b)]=[('0'+q)[b:b+len(w)+2] for q in (l,c,r)]
    return a

if __name__=='__main__':
    print(json.dumps(examples(Path(sys.argv[1]).read_bytes()),separators=(',',':')))
