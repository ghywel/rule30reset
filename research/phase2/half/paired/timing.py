"""Foresee every pulse, just the last one, or parity, on a finite tail."""
from readout import scan

def analyse(m):
    k=(m+1)//2
    n=1<<k
    possible,back=scan(m,True)
    # Each value is a discrepancy bit string, a duration or a parity.
    # -1 means multiple possible results, regardless of which.
    def add(target,vertex,item):
        target[vertex]=item if target.get(vertex,item)==item else -1
    def horizon(mode):
        wave={i*(n+1):0 for i in range(n)}
        answers=wave.copy()
        while wave:
            prev={}
            for s,item in wave.items():
                for p in back(s):
                    z=(p^(p>>k))&1
                    value=-1 if item<0 else (
                        2*item+z if mode=='all' else item+1 if mode=='time' else item^z)
                    add(prev,p,value)
                    add(answers,p,value)
            wave=prev
        assert answers.keys()==possible.keys()
        for h in range(k+1):
            groups={}
            for key,value in answers.items():
                code=key&(((1<<h)-1)*(n+1))
                add(groups,code,value)
                if groups[code]<0:break
            else:return h
        h=k
        ambiguous={s for s,v in answers.items() if v==-1}
        while ambiguous:
            ambiguous={p for s in ambiguous for p in back(s)}
            h+=1
        return h
    return [horizon(mode) for mode in ['parity','time','all']]

if __name__=='__main__':
    print('width parity duration full_trace')
    for m in range(1,22):
        a,b,c=analyse(m)
        assert a==scan(m)[1] and c>=max(a,b)
        print(m,a,b,c,flush=True)
