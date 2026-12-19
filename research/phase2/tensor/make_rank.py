"""Generate the 64 hexadecimal rank words for StripFour.lean. Lean checks the local inequalities."""
from functools import lru_cache
from itertools import product
def mux(z):
    return ((z>>3)^(z>>(2 if z&1 else 1)))&1
def step(v,x,e):
    return (((v<<1)|x) ^ (v|(v>>1)|(e<<5))) & 63
@lru_cache(None)
def rank(u,v):
    if mux(u)!=mux(v) or (u&7)==(v&7):return 0
    return 1+max(rank(step(u,x,e),step(v,x,f)) for x,e,f in product(range(2),repeat=3))
def main():
    print("private def table : Nat → Nat")
    for u in range(64):
        r=sum(rank(u,v) << (4*v) for v in range(64))
        print(f"  | {u} => 0x{r:064x}")
    print("  | _ => 0")
if __name__=='__main__':main()
