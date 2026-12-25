import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'gemini'))
from clock_phase_pairs import last_depth
def forced(word,m,watch,reach):
    full=(1<<m)-1
    x=word; y=full; j=(1+(x>>(m-1))%2); mask=full; pmask=full
    for i in range(3,reach+1):
        z=0; known=0
        for k in range(m-1):
            if ((pmask & ((y & mask)|(z & known)|(mask & known)))>>k)&1:
                known|=2<<k
                z|= (((x^(y|z))>>k)&1)<<(k+1)
        if known>>(m-1)==0:break
        if (z>>(m-1))&1:j=(j+1)%3
        elif j==1:return i
        else:j=0
        x,y,pmask,mask=y,z,mask,known
    return 0
def test(fn,reach=14):
    words=[0]
    for n in range(4,17):
        old=words;words=[]
        for w in old:
            for v in [w*2,w*2+1]:
                ds=[(d,u>>0,k) for u in (v,v^((1<<n)-1)) for k in (1,0)
                    if (d:=fn(u,n-k,1,reach))]
                if not ds:words.append(v)
                elif len(old)<6:
                    d,u,k=min(ds)
                    print('   reject',format(v,'0%db'%n)[::-1],'using',format(u,'0%db'%n)[::-1][:n-k],d,k)
        print(fn.__name__,n,len(words),[format(v,'0%db'%n)[::-1] for v in words[:3]],flush=True)
        if not words or len(words)>100:break
if __name__=='__main__':
    test(forced)
    test(last_depth)
