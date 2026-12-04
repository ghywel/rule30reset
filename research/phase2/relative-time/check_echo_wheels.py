"""Check a western arrival cone and count the singleton's historical-record trials."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
import json


def rule(left, centre, right):
    return left ^ (centre | right)


def cone(row):
    return [rule(*row[i:i+3]) for i in range(len(row)-2)]


def check_echo():
    # Initial interval [-4,+3] at the tick before the new site 0 is hit.
    # The old front is +1, white in Q and black in B.
    tables = {}
    for a, b, c, d in product(range(2), repeat=4):
        counts = Counter()
        for z, w, v, u in product(range(2), repeat=4):
            q = [z, w, v, u, 0, 0, a, b]
            r = [z, w, v, u, 0, 1, c, d]
            hit = None
            readings = []
            for t in range(1, 4):
                q, r = cone(q), cone(r)
                i = 4-t
                readings.append(q[i] ^ r[i])
                if hit is None and q[i-1] != r[i-1]:
                    hit = t-1
                # On the final tick the white/black test for the *next*
                # ordinary update is readable on the observed interval.
                if t == 3 and hit is None and readings[-1] and q[i-1] == 0:
                    hit = 3
            assert readings == [1, int(u == 0 and a == 0), v | a | b]
            counts['age1'] += readings[1]
            counts['age2'] += readings[2]
            if hit is not None:
                counts['L'+str(hit)] += 1
        key = str(a)+str(b)
        values = [counts[k] for k in ('age1','age2','L1','L2','L3')]
        assert key not in tables or tables[key] == values
        tables[key] = values
        assert values[1] == 4*values[4] + 2*values[3]
    return tables


def wheel_step(row, mask):
    # Bit w is the cell at absolute site w-t on tick t.
    return ((row << 2) ^ ((row << 1) | row)) & mask


def seed(lag, width, end, certificate_tick):
    mask = (1 << width)-1
    x = y = 1
    for _ in range(lag):
        y = wheel_step(y,mask)
    minimum = 0
    gains = walls = quiet = 0
    first = []
    checkpoints = {}
    high = 0
    residence_gains = residence_walls = 0
    old_edge = None
    black_since_gain = 0
    first_passages = []
    for t in range(certificate_tick+1):
        errors = x ^ y
        edge = (errors & -errors).bit_length()-1 if errors else width
        if t == certificate_tick:
            assert edge > high, 'increase certificate horizon or tracked width'
            break
        if t < end:
            assert 0 < edge < width
            high = max(high,edge)
            pos = edge-t
            assert pos >= minimum
            previous_minimum = minimum
            if old_edge != edge:
                if old_edge is not None:
                    block_gain = max(whites-height,0)
                    block_wall = int(whites >= height)
                    assert walls_in_visit == block_wall
                    assert gains_in_visit == block_gain
                    residence_walls += block_wall
                    residence_gains += block_gain
                height = pos-minimum
                whites = walls_in_visit = gains_in_visit = 0
                old_edge = edge
            black = (x >> (edge-1)) & 1
            assert black == (y >> (edge-1)) & 1
            if not black:
                whites += 1
            if pos > minimum:
                quiet += 1
            elif black:
                walls += 1
                walls_in_visit += 1
                black_since_gain += 1
            else:
                gains += 1
                gains_in_visit += 1
                minimum -= 1
                if len(first_passages) < 12:
                    first_passages.append(black_since_gain)
                black_since_gain = 0
            if pos <= 0 and t < 14:
                first.append([t,edge,pos,black])
            if t+1 in (100,1000,10000,24000,40000,60000,80000,83999,end):
                checkpoints[t+1] = [gains,walls,quiet,walls-gains]
        x, y = wheel_step(x,mask), wheel_step(y,mask)
        if t < end:
            next_errors = x ^ y
            next_edge = (next_errors & -next_errors).bit_length()-1 if next_errors else width
            assert (next_edge > edge) == bool(black)
            assert minimum == min(previous_minimum, next_edge-(t+1))
    assert residence_gains+gains_in_visit == gains and residence_walls+walls_in_visit == walls
    assert gains+walls+quiet == end
    return {'lag':lag,'width':width,'transitions':end,'certificate tick':certificate_tick,
            'certified wheels below':edge,'highest wheel sampled':high,
            'counts [gains, black trials, quiet, black minus gains]':checkpoints,
            'black trials before first gains':first_passages,'first nonpositive positions':first}


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['echo','wheel16','wheel64'])
    args = parser.parse_args()
    if args.mode == 'echo':
        result = check_echo()
    elif args.mode == 'wheel16':
        result = seed(16,40000,24000,40000)
    else:
        result = seed(64,87866,84000,140000)
    print(json.dumps(result,indent=2))
