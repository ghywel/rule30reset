"""Can a periodic calendar of ordinary white bases in a band hide a nonperiodic adjacent pair?

The two layers of a free-boundary product strip represent observations one proposed
period apart. Retain equal base indicators and test every recurrent component.
"""
import argparse
from collections import defaultdict

from triangle_avoidance import scc, heights, classes_for, step


def markers(word, width, base):
    return sum(1 << j for j in range(width-base+1)
               if ((word >> j) & ((1 << base)-1)) == 0)


def signature(word, offset):
    pair = (word >> offset) & 3
    return 1 if pair & 1 else pair


def rigid_relation(states, width):
    # A functional relation gives a finite deterministic successor on each
    # lag-P subsequence, hence eventually periodic masked readings.
    for j in range(width-1):
        for reverse in (False, True):
            image = {}
            for a, b in states:
                x, y = signature(a, j), signature(b, j)
                if reverse:
                    x, y = y, x
                if image.setdefault(x, y) != y:
                    break
            else:
                return True
    return False


def check(width, base):
    buckets = defaultdict(list)
    for word in range(1 << width):
        buckets[markers(word, width, base)].append(word)
    pairs = [(a, b) for group in buckets.values() for a in group for b in group]
    index = {pair: i for i, pair in enumerate(pairs)}
    children = [set(step(width,l,r,w) for l in (0,1) for r in (0,1)) for w in range(1 << width)]
    succ = [[index[(x,y)] for x in children[a] for y in children[b] if (x,y) in index]
            for a,b in pairs]
    comp,nc = scc(succ)
    _,members = heights(succ,comp,nc)
    cycles = classes_for(succ,comp,nc,members,width,need_rigid=False)
    ambiguous = []
    for period, levels, _ in cycles.values():
        xy = [pairs[n] for n in levels]
        if rigid_relation(xy,width):
            continue
        fixed_layer = False
        for layer in (0,1):
            for j in range(width-1):
                phases = {}
                for n,d in levels.items():
                    sym = signature(pairs[n][layer], j)
                    if phases.setdefault(d % period, sym) != sym:
                        break
                else:
                    fixed_layer = True
                    break
            if fixed_layer:
                break
        if not fixed_layer:
            ambiguous.append(len(xy))
    print(f"base={base} width={width} states={len(pairs)} recurrent={len(cycles)} "
          f"unresolved={len(ambiguous)} largest={max(ambiguous, default=0)}",flush=True)
    return not ambiguous


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("base",type=int)
    cli.add_argument("last_width",type=int)
    args = cli.parse_args()
    for w in range(args.base, args.last_width+1):
        if check(w,args.base):
            break
