"""Read the same mask indefinitely, with no period imposed on the two inputs."""
from pulses import dry,show
from collections import Counter

def scan(z,p,cap=128,budget=50000):
    live=[0]
    peak=1
    mask=0
    for n in range(1,cap+1):
        bit=1<<(n-1)
        if z>>((n-1)%p)&1:mask+=bit
        # The colours can be exchanged. At the first difference only grow
        # the representative whose bit is 0.
        live=[v for w in live for v in ((w,) if mask==bit else (w,w+bit))
              if dry(v,n) and dry(v^mask,n)]
        peak=max(peak,len(live))
        if len(live)==0:return n,peak
        if len(live)>budget:return -n,peak
    return 0,peak

if __name__=='__main__':
    for p in (2,4,8):
        results={z:scan(z,p) for z in range(1<<p) if (z>>(p//2))!=z% (1<<(p//2))}
        print('least period',p,len(results),'extinction',sorted(Counter(n for n,_ in results.values()).items()),'peak',max(h for n,h in results.values()))
        print('first survivors', [show(z,p) for z,(n,_) in results.items() if n<=0][:12])
        print('first late kills', [(show(z,p),n) for z,(n,_) in results.items() if n>18][:12])
    for bits in ['1','10','1011','11010111','1001100000010101']:
        p=len(bits)
        print(bits,[scan(int((bits[t:]+bits[:t])[::-1],2),p)[0] for t in range(p)])
