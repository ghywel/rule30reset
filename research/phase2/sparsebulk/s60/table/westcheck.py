# independent of the bit tricks: build histories cell by cell and count western words
import itertools
def count(n):
    T=n+1; W=set(); w=T+1
    for bits in itertools.product((0,1),repeat=n):
        # right half: cells 1..n decide sites 1 up to time n-1
        cen=[t%2 for t in range(T+1)]
        right=[list(bits)]
        for t in range(n):
            r=right[-1]; right.append([ (cen[t] if i==0 else r[i-1])^(r[i]|r[i+1]) for i in range(len(r)-1)])
        # solve columns to the left
        c0=cen; c1=[right[t][0] if len(right[t]) else 0 for t in range(n)]
        col=[c0[t+1]^(c0[t]|c1[t]) for t in range(n)]; prev=c0; word=[]
        for j in range(n):
            word.append(col[0]); new=[col[t+1]^(col[t]|prev[t]) for t in range(len(col)-1)]; prev,col=col,new
        W.add(tuple(word))
    return len(W)
print([(n,count(n)) for n in range(1,14)])
