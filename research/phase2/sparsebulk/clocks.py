"""Find actual G joins and test other short clocks for rightward forcing."""
from ancestry import tori,cycle,canon
from forcing import cost
from seam import tail

def joins():
    chosen={}
    count=0
    for m in range(1,11):
        for b in range(1<<m):
            if not b&1 or any(not (b>>i&1 or b>>((i+1)%m)&1) for i in range(m)):continue
            count+=1
            v=[0,1]+[j for i in range(m) for j in [b>>i&1,1]]
            u,a=0,sum(c<<i for i,c in enumerate(v))
            seen={}
            cols=[]
            while (u,a) not in seen:
                seen[u,a]=len(cols)
                cols.append(a)
                u,a=a,((a>>1)|((a>>2&1)<<(2*m+1)))^(a|u)
            k=seen[u,a]
            n=len(cols)-k
            if n>155: continue
            bulk=bytes(y>>2&1 for y in cols[k:])
            p=next(j for j in range(1,2*m+1) if all((c>>2&((1<<(2*m))-1))==
                sum((c>>(2+(i+j)%(2*m))&1)<<i for i in range(2*m)) for c in cols[k:]))
            if p>10:continue
            key=(p,len(canon(bulk)),min(cycle(canon(bulk))))
            r=(k,''.join(map(str,v)),n,''.join(str(c&1) for c in cols))
            if key not in chosen or r<chosen[key]:chosen[key]=r
    print('traces',count,flush=True)
    return chosen

def check():
    J=joins()
    for p in range(1,11):
        left=set(tori(p))
        while left:
            x=min(left,key=lambda a:(len(a),a))
            left-=cycle(x)
            n=len(x)
            z=sum(b<<i for i,b in enumerate(x))
            print('clock',p,n,z,end=' ',flush=True)
            if (p,n,x) in J:
                print('YES',*J[p,n,x],flush=True)
                continue
            if n==1:print('vacuum',flush=True);continue
            widths=[]
            for j in range(n):
                w=next((w for w in range(1,14) if cost(n,z,j,w)),None)
                if w is None:
                    print('open at',j,flush=True)
                    break
                widths.append(w)
            else:
                print('forced',max(widths),'terminal', [tail(n,z,k) for k in range(max(widths))],flush=True)
if __name__=='__main__':check()
