import sys, re, numpy as np
name=sys.argv[1]; word=open('words/'+name).read() if len(sys.argv)<3 else sys.argv[2]
A=set(np.load('A.npy').tolist())
v=[int(x) for l in open(name+'.sol') if l[0]=='v' for x in l.split()[1:]]
S=len(word); W=20+4*(S-1); row=[1 if v[i]>0 else 0 for i in range(W)]
print('initial',''.join(map(str,row)))
ok=True; r=row; b=''
for t in range(4*(S-1)+1):
    if t%4==0:
        x=sum(c<<j for j,c in enumerate(r[:20])); ina=x in A; ok&=ina; b+=str(r[0])
        print(t//4, ''.join(map(str,r[:110])), '' if ina else 'OUT')
    p=[int(t%4!=0)]+r; r=[a^(c|d) for a,c,d in zip(p,p[1:],p[2:])]
print(ok, all(q in ('?',s) for q,s in zip(word,b)))
