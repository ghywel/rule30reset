"""Direct seed returns, in both bit orders. No archive or reference input."""
from hashlib import sha256
from pathlib import Path

def cost(p):
    return 4*p*p+3*p+1

def main():
    print("observed.py",sha256(Path(__file__).read_bytes()).hexdigest())
    ages=[4096,8192,16384,32768,65536,72182,78978,98304,131072,177578,196608,262144]
    jobs={}
    for a in ages:
        for p in [8,16,32,64]:
            T=a-cost(p)
            if T>=0:
                for s in [T,T+p]:
                    jobs.setdefault(s,[]).append((a,p))
    # Ordinary row, west at high bit. Also perform the moving-edge
    # update independently from neighbourhood truth masks, west low.
    x=y=1
    raw={}
    for t in range(max(ages)+1):
        if t in jobs:
            assert x.bit_length()==2*t+1
            assert int(bin(x)[2:][::-1],2)==y
            for key in jobs[t]:
                raw.setdefault(key,[]).append((t,x,y))
        x=x^((x<<1)|(x<<2))
        w,c,e=y<<2,y<<1,y
        y=(~w&c)|(~w&e)|(w&~c&~e)
    print('age | last returning index for p=8,16,32,64 | best p | white-run cap')
    for a in ages:
        ks=[]
        best=(a,0)
        for p in [8,16,32,64]:
            if (a,p) not in raw:
                ks.append('-')
                continue
            (s,u,v),(t,x,y)=raw[a,p]
            assert s==a-cost(p) and t==s+p
            diff=v^y
            k=(diff&-diff).bit_length()-2
            assert k==2*t-((u<<(2*p))^x).bit_length()
            ks.append(str(k))
            k=min(k,a-4*p-3)
            if k>=3:best=min(best,(a+2-k,p))
        print(a,' '.join(ks),best[1],best[0])
        if a in (72182,78978):assert int(ks[1])=={72182:53203,78978:58282}[a]
        if a>=131072:assert best[0]*10 < 3*a
if __name__=='__main__':main()
