"""Check the conditional doubly stochastic map against every small physical cone."""
from collections import Counter, defaultdict
import csv
from itertools import product
from math import fsum, log2
from pathlib import Path


def forward(west, east, inside, n, d):
    adjacent = 0
    mask = (1 << (d-1))-1
    for t in range(n):
        a, b = west>>t & 1, east>>t & 1
        word = a | inside<<1 | b<<d
        adjacent |= ((word>>(d-1)) & 1) << t
        inside = ((word ^ (word>>1 | word>>2))) & mask
    return adjacent, inside


def verify(n, d):
    # A cone of two sites at -d and 0 spans d+2n-1 sites; the next eastern bit adds one more.
    histories = defaultdict(Counter)
    rectangles = defaultdict(Counter)
    for row in range(1 << (d+2*n)):
        initial = (row>>n) & ((1<<(d-1))-1)
        w = v = b = 0
        for t in range(n):
            v |= (row >> (n-1) & 1) << t
            w |= (row >> (n+d-2) & 1) << t
            b |= (row >> (n+d-1) & 1) << t
            row = (row<<1) ^ (row | row>>1)
        answer = row >> (n+d-1) & 1
        histories[b,answer][v,w] += 1
        rectangles[b,answer][v,initial] += 1
    total_far_collision = total_near_collision = 0
    for b in range(1<<n):
        cells = Counter()
        final = set()
        for v, z in product(range(1<<n),range(1<<(d-1))):
            w, f = forward(v,b,z,n,d)
            assert (w,f) not in final
            final.add((w,f))
            cells[v,w] += 1
        assert len(final) == 2**(n+d-1)
        masses = []
        for answer in range(2):
            mass = histories[b,answer]
            west = Counter()
            near = Counter()
            for (v,w), count in mass.items():
                west[v] += count
                near[w] += count
            for v,w in product(range(1<<n),repeat=2):
                assert mass[v,w]*2**(d-1) == cells[v,w]*near[w]
            assert sum(p*p for p in west.values()) <= sum(p*p for p in near.values())
            assert 2**(d-1)*sum(p*p for p in west.values()) >= sum(p*p for p in near.values())
            # Given b, (v,initial) specifies the entire western rectangle.
            # For each fixed adjacent word its final state is uniform even
            # after additionally specifying the next eastern answer.
            for v,z in product(range(1<<n),range(1<<(d-1))):
                w,_ = forward(v,b,z,n,d)
                assert rectangles[b,answer][v,z]*(1<<(d-1)) == near[w]
            masses.append((west,near))
        err_far = sum(min(masses[0][0][v],masses[1][0][v]) for v in range(1<<n))
        err_near = sum(min(masses[0][1][w],masses[1][1][w]) for w in range(1<<n))
        assert err_far >= err_near
        if d == n:
            hidden_mask = (1 << (n-1))-1
            trace_for_seed = {z: forward(0,b,z,n,d)[0] & hidden_mask for z in range(hidden_mask+1)}
            assert len(set(trace_for_seed.values())) == hidden_mask+1
            initial_counts = rectangles[b,0] + rectangles[b,1]
            for (v,z), count in initial_counts.items():
                assert count == initial_counts[0,z]
                assert forward(v,b,z,n,d)[0] & hidden_mask == trace_for_seed[z]
        if d == 2:
            far = masses[0][0] + masses[1][0]
            near = masses[0][1] + masses[1][1]
            far_collision = sum(p*p for p in far.values())
            near_collision = sum(p*p for p in near.values())
            if b % (1 << (n-1)):
                assert err_far == err_near
                assert 2*far_collision == near_collision
            total_far_collision += far_collision
            total_near_collision += near_collision
    if d == 2:
        scale = 3**(n-1)
        assert total_near_collision <= 2*total_far_collision
        assert 2*scale*total_far_collision <= (scale+2**(n-1))*total_near_collision


def verify_shared_west():
    # Directly resample the east at fixed initial west. No imposed temporal driver.
    reference = Path(__file__).with_name("front-check.tsv")
    for record in csv.DictReader(reference.read_text().splitlines(), delimiter="\t"):
        ticks = int(record["L"])
        bins = Counter()
        for west in range(1 << (ticks+1)):
            traces = Counter()
            for east in range(1 << ticks):
                row = west | east << (ticks+1)
                trace = 0
                for t in range(ticks+1):
                    trace |= ((row >> ticks) & 1) << t
                    row = (row << 1) ^ (row | row >> 1)
                traces[trace] += 1
            bins.update(traces.values())
        assert 2*sum(bins.values()) == int(record["pair_words"])
        assert 2*sum(m*m*f for m,f in bins.items()) == int(record["collision_numerator"])
        entropy = ticks - fsum(m*f*log2(m) for m,f in bins.items()) / (1 << (2*ticks+1))
        assert abs(entropy-float(record["G"])) < 5.1e-10


if __name__ == "__main__":
    for d in range(1,6):
        for n in range(1,6):
            verify(n,d)
    print("25 rectangles and every positive-mass endpoint word passed")
    verify_shared_west()
    print("Shared-west physical survival and conditional entropy match all tabulated small cones")
