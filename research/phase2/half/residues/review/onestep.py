"""claudeM5: one step. If the count and the first moment are right but the row is wrong, some run died out and another kept two or more cells."""
import itertools
F=lambda x:(x>>1)^(x|(x<<1))   # west = higher bit
bits=lambda v:[j for j in range(v.bit_length()) if v>>j&1]
n=0;bad=0;ex=None
for x0 in range(1,1<<13,2):
    x=x0<<2; y=F(x); base=y&~x; runs=[]; b=bits(x)
    for j in b:
        if runs and runs[-1][-1]==j-1: runs[-1].append(j)
        else: runs.append([j])
    s=x; m0=sum(bits(y)); c0=bin(y).count('1')
    while True:
        if not s&(s<<1):
            u=base|s
            if u!=y and bin(u).count('1')==c0 and sum(bits(u))==m0:
                k=[sum(s>>j&1 for j in r) for r in runs]; n+=1
                if not(min(k)==0 and max(k)>=2): bad+=1
                elif ex is None: ex=(bin(x0),k)
        if not s: break
        s=(s-1)&x
print('one-step false rows with right count and moment, width 13:',n,'without a dead run and a double run:',bad,'first',ex)
