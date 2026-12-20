"""Find a parity contradiction using only the new exterior readings."""
from itertools import product
from pathlib import Path
import argparse

def edge(q):
    # M306 packs L W C E. Never read bit 1 (the actual centre).
    l,w,e = (q>>3)&1,(q>>2)&1,q&1
    return (2, l ^ (1-w)) if e else (1,w)

def cycle(reports,p):
    """A nonempty list of report indices witnesses an inconsistent cycle."""
    adj=[[] for _ in range(p)]
    for t,(step,parity) in enumerate(reports):
        x,y=t%p,(t+step)%p
        adj[x].append((y,parity,t))
        adj[y].append((x,parity,t))
    colours=[None]*p
    parent=[None]*p
    def path(x):
        while parent[x] is not None:
            x,t=parent[x]
            yield t
    for start in range(p):
        if colours[start] is not None:
            continue
        colours[start]=0
        stack=[start]
        while stack:
            x=stack.pop()
            for y,b,t in adj[x]:
                c=colours[x]^b
                if colours[y] is None:
                    colours[y]=c
                    parent[y]=(x,t)
                    stack.append(y)
                elif colours[y]!=c:
                    return sorted({t} ^ set(path(x)) ^ set(path(y)))
    return []

def check_cycle(reports,p,proof):
    """All phases cancel and the XOR of the selected observations is one."""
    total=0
    phases=set()
    for t in proof:
        step,b=reports[t]
        total ^= b
        phases ^= {t%p}
        phases ^= {(t+step)%p}
    assert len(proof)<=p and not phases and total==1

def direct(reports,p):
    return any(all(v[t%p]^v[(t+k)%p]==b for t,(k,b) in enumerate(reports))
               for v in product(range(2),repeat=p))

def simulate(n,centre,east):
    # Invert the western triangle, then replay the entire cone directly.
    from false_witness import cone,evolve
    row=cone(centre,east)
    out=[]
    for t in range(n):
        m=len(row)//2
        q=sum(row[m+i]<<(1-i) for i in (-2,-1,0,1))
        assert row[m]==centre[t]
        j,b=edge(q)
        assert b==centre[t]^centre[t+j]
        out.append((j,b))
        row=evolve(row)
    return out

def run():
    tests=0
    for p in range(1,6):
        for reports in product(((1,0),(1,1),(2,0),(2,1)),repeat=p+2):
            proof=cycle(reports,p)
            assert bool(proof)!=direct(reports,p)
            if proof:
                check_cycle(reports,p,proof)
            tests+=1
    print(tests,'report windows checked against all colourings, p = 1 through 5')
    # A shorter window can hide a last mismatch on a general Rule 30 row.
    for p in range(2,65):
        width=p+2-(p%2)
        word=[int(i==p or (p%2 and i==p-2)) for i in range(1,p+1)]
        c=[0]+[word[i%p] for i in range(width+1)]
        reports=simulate(width,c,lambda i:int(p%2==0 and i==2))
        assert not cycle(reports[:-1],p)
        check_cycle(reports,p,cycle(reports,p))
    print('One fewer report fails on constructed first-entry rows for p = 2 through 64')
    n=130
    row=[0]*(n+2)+[1]+[0]*(n+2)
    from false_witness import evolve
    readings=[]
    for t in range(n):
        m=len(row)//2
        readings.append(edge(sum(row[m+i]<<(1-i) for i in (-2,-1,0,1))))
        row=evolve(row)
    for p in (2,3,4,5,7,11,16):
        width=p+2-(p%2)
        for s in range(len(readings)-width+1):
            data=readings[s:s+width]
            proof=cycle(data,p)
            if proof:
                check_cycle(data,p,proof)
                print('p',p,'window start',s,'conflict at ticks',[s+t for t in proof])
                break
        else:
            raise AssertionError(p)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quad',type=Path,help='M306 quad file')
    parser.add_argument('--period',type=int)
    parser.add_argument('--start',type=int,default=0)
    args=parser.parse_args()
    if args.quad is None:
        run()
    else:
        p=args.period
        if not p or p<1 or args.start<0:
            parser.error('need positive --period and nonnegative --start')
        n=p+2-p%2
        with args.quad.open('rb') as f:
            f.seek(args.start)
            data=list(map(edge,f.read(n)))
        if len(data)<n:
            parser.error('window extends past input')
        proof=cycle(data,p)
        if proof:
            check_cycle(data,p,proof)
            print('Conflict. Tick, step, required XOR')
            for i in proof:
                print(args.start+i,*data[i])
        else:
            print('Compatible in this window. No conclusion about other dates.')
