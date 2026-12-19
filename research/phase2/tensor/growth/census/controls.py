"""Cross-check the graph solver against exhaustive orientation choices."""
import random
from itertools import product
from recheck import impossible, pair_only, observations, tick

def literal(data, p):
    keys = list({k for t,k,a in data})
    for values in product(range(2),repeat=len(keys)):
        f = dict(zip(keys,values))
        assigned = {}
        if all(assigned.setdefault(t%p, f[k]^a)==f[k]^a for t,k,a in data):
            return False
    return True

def main():
    rng = random.Random(49)
    seed = [1]
    for _ in range(150):
        seed.append(tick(seed[-1]))
    # Mix genuine compulsory readings with arbitrary binary equation
    # systems. Synthetic instances test the solver, not Rule 30.
    hits = {6,7,10,17,32,38,43,57,76,82,87,112,115,127,139}
    rejected = extra = 0
    for i in range(1000):
        d = rng.randrange(1,4)
        p = rng.randrange(1,10)
        if i%2:
            chosen = {t for t in hits if rng.randrange(3)}
            inp = observations(seed, chosen, d, 0)
        else:
            inp = [(t,(rng.randrange(1<<d),),rng.randrange(2))
                   for t in rng.sample(range(160),rng.randrange(1,22))]
        ans = impossible(inp,p)
        assert ans == literal(inp,p)
        simple = pair_only(inp,p)
        assert not simple or ans
        rejected += ans
        extra += ans and not simple
    print('1000 checks, rejected',rejected,'including',extra,'missed by pair tests')
if __name__ == '__main__':
    main()
