"""claudeM5: independent test of two_tick_deficit with random increasing weights (own code, kit orientation: west = smaller index)."""
import random
rng=random.Random(9); f=lambda a,b,c:a^(b|c)
def ev(r): return {i:f(r.get(i-1,0),r.get(i,0),r.get(i+1,0)) for i in range(min(r)-1,max(r)+2)}
tests=wrong=0; least=None; mis=0
for _ in range(60000):
    n=rng.randrange(3,16); x={i:rng.random()<.65 for i in range(n)}; x={i:int(v) for i,v in x.items()}
    y=ev(x); z=ev(y); u={}
    for i in range(-1,n+1):
        if x.get(i,0): u[i]=int(rng.random()<.5 and not(u.get(i-1,0) and x.get(i-1,0))) if rng.random()<.4 else y[i]
        else: u[i]=y[i]
    if u==y or any(x.get(i,0)and x.get(i+1,0)and u[i]and u.get(i+1,0) for i in u): continue
    w=ev(u)
    if any(w[i]!=z[i] and not u.get(i,0) for i in w) or any(u.get(i,0)and u.get(i+1,0)and z.get(i,0)and z.get(i+1,0) for i in range(-2,n+2)): continue
    b=n+3; m=n+10; g=[rng.randrange(1,4)]
    for _ in range(m): g.append(g[-1]+rng.randrange(1,4))
    W=lambda r,e: sum(g[j]*r.get(e-j,0) for j in range(m))
    miss=sum(y[i] and not u[i] for i in y)+sum(w[i] and not z[i] for i in w)
    d=W(y,b)+W(w,b+1)-W(u,b)-W(z,b+1); tests+=1; wrong+=d<miss; mis=max(mis,miss); least=min(least,d-miss) if least is not None else d-miss
print('two-tick returns tested',tests,'violations',wrong,'least slack',least,'most missing cells',mis)
