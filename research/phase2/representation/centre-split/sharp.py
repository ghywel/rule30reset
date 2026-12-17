"""First possible centre disagreement over all completions of a given east prefix.
Use reduced ordered Boolean decision diagrams. No external packages.
"""
from functools import cache
import json
from forecast import seed, distance, neg, known_lengths
from replay import evolve

assert __debug__


def direct(x, width, horizon):
    for i in range(horizon+1):
        yield (x >> (width+i)) & 1
        x = evolve(x)


def measure(w, e, width, horizon=36, budget=1_000_000):
    assert e  # all selected rows have an eastern black
    d = distance(neg(e), width)
    lengths = known_lengths(w,d)
    # Unobserved east cells are free, including those beyond the initial width.
    pad = max(0, horizon-width)
    z = ((w << width) | e) << pad
    end = width + pad
    trace = list(direct(z, end, horizon))
    # 0 and 1 are terminals. Each other entry queries the indicated position.
    table = [(horizon+1,0,0),(horizon+1,1,1)]

    @cache
    def node(i, lo, hi):
        if lo == hi:
            return lo
        if len(table) >= budget:
            raise OverflowError
        assert i < min(table[lo][0],table[hi][0])
        table.append((i,lo,hi))
        return len(table)-1

    @cache
    def apply(op, a, b):
        if a < 2 and b < 2:
            return a | b if op == 'or' else a ^ b
        i = min(table[a][0],table[b][0])
        def branch(x, side):
            return table[x][1+side] if table[x][0] == i else x
        return node(i, *(apply(op,branch(a,s),branch(b,s)) for s in (0,1)))

    @cache
    def cell(t, j):
        if j == 0:
            return trace[t]
        if t == 0:
            return node(j,0,1)
        return apply('xor',cell(t-1,j-1),apply('or',cell(t-1,j),cell(t-1,j+1)))

    def original(j):
        return (z >> (end-j)) & 1

    def restrict(x, k):
        while table[x][0] <= k:
            x = table[x][1+original(table[x][0])]
        return x

    @cache
    def change(x, target):
        # Smallest number of flipped sites reaching this terminal.
        if x < 2:
            return () if x == target else None
        j,lo,hi = table[x]
        choices = []
        for value,y in enumerate((lo,hi)):
            rest = change(y,target)
            if rest is not None:
                choices.append(((j,) if original(j) != value else ()) + rest)
        return min(choices,key=len)

    out = {}
    checked = 0
    try:
        for t in range(horizon):
            if trace[t] == 0:
                x = cell(t,1)
                target = 1-restrict(x,horizon)
                for k in range(d+1):
                    if k in out:
                        continue
                    y = restrict(x,k)
                    if y < 2:
                        continue
                    sites = change(y,target)
                    assert min(sites) > k
                    other = z ^ sum(1 << (end-j) for j in sites)
                    compare = list(direct(other,end,t+1))
                    assert compare[:-1] == trace[:t+1] and compare[-1] != trace[t+1]
                    out[k] = dict(first_possible_change=t+1,flip_east=sites)
            checked = t+1
            if d in out:
                break
    except OverflowError:
        pass
    if d in out:
        assert out[d]['first_possible_change'] > sum(lengths)
    return dict(D=d,run_lengths=lengths,first_witness_by_prefix=out,
                checked=checked,nodes=len(table))


if __name__ == '__main__':
    rows = {t:measure(*seed(t),t) for t in (64,68,128,32,21)}
    rows['padded_6'] = measure(0,6,7)
    print(json.dumps(rows,indent=2))
