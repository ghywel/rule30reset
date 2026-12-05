"""claudeCloud_centre_blind.py: does the settled west remember the centre column? (ledger K126)

Wheel coordinates: bit w of row t is the cell at site w - t, so the single seed's row 0 is the integer 1, one Rule 30
tick is r -> (r << 2) ^ ((r << 1) | r), and the centre at tick t is bit t of row t.  Wheel w only ever reads wheels
w - 1 and w - 2, so the bits 0..t of row t (sites -t..0, the west half) follow from the centre column alone:

    driven:  r(t+1) = step(r(t)) restricted to bits 0..t, with bit t+1 set to the driver's value d(t+1).

With the driver equal to the seed's own centre column this is the seed's west half exactly (checked below).  The final
phase of each wheel is certified by the lag-64 rule (rows T and T - 64 agree on bits 0..p-1, so every wheel below p
has a period dividing 64 from then on).  For each altered driver (the true centre to tick K, then white, black or
fair coins) the program compares the certified final phases with the seed's own and prints the number of wheels
whose final phase changed and the lowest one.  The edge rule of kit Rule30ErrorEdge predicts that the lowest changed
wheel, if any, is the child w + 1 of a wheel w that is eventually white in the seed.

    usage: python3 claudeCloud_centre_blind.py T            prints one JSON object
"""
import json, random, sys

P = 64


def main():
    T = int(sys.argv[1])
    mask = (1 << (T + 2)) - 1

    def step(r):
        return ((r << 2) ^ ((r << 1) | r)) & mask

    # the seed, its centre column, and its last P + 1 west halves
    r, centre, seed_last = 1, [], {}
    for t in range(T + 1):
        centre.append((r >> t) & 1)
        if t >= T - P:
            seed_last[t] = r & ((1 << (t + 1)) - 1)
        r = step(r)

    def driven(d):
        r, last = d[0], {}
        for t in range(T):
            r = step(r) & ((1 << (t + 1)) - 1)
            r |= d[t + 1] << (t + 1)
            if t + 1 >= T - P:
                last[t + 1] = r
        return last

    def certify(last):
        ag = last[T] ^ last[T - P]
        p = (ag & -ag).bit_length() - 1 if ag else T
        return p, [last[t] & ((1 << p) - 1) for t in range(T - P, T)]

    own = driven(centre)
    exact = all(own[t] == seed_last[t] for t in own)
    pA, fA = certify(own)
    ever_black = 0
    for f in fA:
        ever_black |= f
    white = [w for w in range(pA) if not (ever_black >> w) & 1]
    out = {"T": T, "driven_equals_seed": exact, "certified": pA, "eventually_white": white,
           "children": [w + 1 for w in white], "drivers": []}
    drivers = []
    for K in [0, 1, 2, 3, 5, 10, 50, 500]:
        drivers.append(("white after %d" % K, centre[:K + 1] + [0] * (T - K)))
    for K in [10, 50, 500]:
        drivers.append(("black after %d" % K, centre[:K + 1] + [1] * (T - K)))
    for K in [50, 500]:
        for seed in [1, 2, 3, 4]:
            rng = random.Random(seed)
            drivers.append(("coins %d after %d" % (seed, K), centre[:K + 1] + [rng.randint(0, 1) for _ in range(T - K)]))
    children = set(w + 1 for w in white)
    for name, d in drivers:
        pB, fB = certify(driven(d))
        m = min(pA, pB)
        mm = (1 << m) - 1
        diff = 0
        for a, b in zip(fA, fB):
            diff |= (a ^ b) & mm
        low = (diff & -diff).bit_length() - 1 if diff else None
        out["drivers"].append({"driver": name, "certified": pB, "changed": bin(diff).count("1"), "lowest": low,
                               "lowest_is_child_of_white": (low is None) or (low in children)})
        print(name, pB, bin(diff).count("1"), low, file=sys.stderr, flush=True)
    print(json.dumps(out))


if __name__ == "__main__":
    main()
