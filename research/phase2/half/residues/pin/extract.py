import sys
from verify import check
from pathlib import Path
moves={x:(a,b) for x,a,b in (map(int,l.split()) for l in Path(sys.argv[1]).read_text().splitlines()[1:])}
def extract(start):
    seen=set(start)
    q=list(start)
    for x in q:
        for y in moves[x]:
            if y not in seen:
                seen.add(y)
                q.append(y)
    print(start,len(seen))
    return q
if __name__=='__main__':
    extract([2287006]);extract([2581572])
    q=extract([2287006,2581572])
    with open('closed.txt','w') as f:
        print(22,len(q),file=f)
        for x in q:print(x,*moves[x],file=f)
