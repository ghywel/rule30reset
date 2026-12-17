"""R235. All 16-bit western references, exact conditional gates and branching.
Positions in the packed west and in traces start at bit zero, nearest or earliest.
Python 3.10+ with assertions enabled. No external packages.
"""
import hashlib
import json
from functools import lru_cache
from itertools import combinations
from replay import evolve

assert __debug__


def mask(h):
    return (1 << h)-1


def gate_visibility(observations, h):
    """For each (pin, OR) word return mask of forced ORs. A lane is an east input."""
    n = 1 << h
    all_east = mask(n)
    # Stripe blocks of length 2^j, starting with zeros, for east digit j+1.
    east = [all_east // ((1 << (1 << j))+1) << (1 << j) for j in range(h)]
    out = {}

    def drive(d, x, groups):
        # All groups have the same past centre driver. In each group all past
        # ORs agree too. live consists of precisely its initial eastern parents.
        for colour in (0,1):
            if not any((c >> d) & 1 == colour for _,words,_ in groups for c,_ in words):
                continue
            selected = []
            gate = all_east if colour else x[0]
            for live, words, locked in groups:
                kids = [[],[]]
                for c,m in words:
                    if (c >> d) & 1 == colour:
                        kids[(m >> d) & 1].append((c,m))
                one = live & gate
                zero = live ^ one
                forced = locked | ((1 << d) if not (zero and one) else 0)
                for allowed,kw in zip((zero,one),kids):
                    if not kw:
                        continue
                    assert allowed
                    if d+1 == h:
                        for z in kw:
                            out[z] = forced
                    else:
                        selected.append((allowed,kw,forced))
            if selected:
                pred = [all_east if colour else 0]+x
                drive(d+1, [pred[j] ^ (x[j] | x[j+1]) for j in range(len(x)-1)], selected)
    drive(0,east,[(all_east,sorted(set(observations)),0)])
    return out


def observations(row, offset, h):
    c = m = 0
    for j in range(h):
        pair = (row >> (offset+j-1)) & 3
        c |= (pair >> 1) << j
        m |= int(pair != 0) << j
        row = evolve(row)
    return c,m,(row >> (offset+h)) & 1


def local_tests():
    # Independent oracle. A western child is distinguished iff its sibling
    # cannot lead to the same centre word, including the NEXT centre digit.
    rows = 0
    for h in range(1,7):
        sample = []
        oracle = [dict() for _ in range(h)]
        for x in range(1 << (2*h+1)):
            w = x >> (h+1)
            c,m,last = observations(x,h,h)
            trace = c | (last << h)
            sample.append((w,c,m,trace))
            for d,tbl in enumerate(oracle):
                key = (w & mask(d),trace & mask(d+2))
                tbl[key] = tbl.get(key,0) | (1 << ((w >> d) & 1))
        vis = gate_visibility(((c,m) for _,c,m,_ in sample),h)
        for w,c,m,trace in sample:
            val = sum((tbl[w & mask(d),trace & mask(d+2)] != 3) << d
                      for d,tbl in enumerate(oracle))
            assert val == vis[c,m]
        rows += len(sample)
    return rows


def seed_rows(n,h):
    row = 1
    w, pin, gate = [],[],[]
    for i in range(n+h):
        z = row >> i
        w.append((z >> 1) & mask(h))
        pin.append(z & 1)
        gate.append((z & 1) | ((row >> (i-1)) & 1 if i else 0))
        row = evolve(row)

    def pack(seq,i,length):
        return sum(seq[i+k] << k for k in range(length))
    obs = [(pack(pin,i,h),pack(gate,i,h)) for i in range(n)]
    vis = gate_visibility(obs,h)
    rows = []
    for i,(c,m) in enumerate(obs):
        v = vis[c,m]
        assert c & ~v == 0
        rows.append((w[i],c,v, c | (pin[i+h] << h)))
    return rows


def bits(x,h):
    return format(x,'0%db' % h)[::-1]


def references(west, flags, trace, h, start):
    # Index witnesses for every departure by the departing prefix including its last digit.
    idx = [dict() for _ in range(h)]
    for i,(w,f) in enumerate(zip(west,flags)):
        while f:
            d = (f & -f).bit_length()-1
            idx[d].setdefault((w & mask(d+1)) ^ (1 << d),i)
            f &= f-1

    def ages(r):
        return {d:tbl[r & mask(d+1)]+start for d,tbl in enumerate(idx) if r & mask(d+1) in tbl}
    scores = [sum((r & mask(d+1)) in tbl for d,tbl in enumerate(idx)) for r in range(1<<h)]
    best = scores.index(max(scores))
    example = ages(best)
    assert len(set(trace[i-start] for i in example.values())) == len(example)
    periodic = {}
    for p in range(1,5):
        for z in range(1 << p):
            period = bits(z,p)
            key = int((period*h)[:h][::-1],2)
            if not any(p%k==0 and period[:k]*(p//k)==period for k in range(1,p)):
                periodic[period] = list(ages(key))
    return dict(maximum=max(scores),optimal_count=scores.count(max(scores)),
                reference=bits(best,h),witnesses=example,periodic=periodic)


def branching(west, flags, trace, h, limit=2_000_000):
    # Rows at a node. Low h bits give visibility, high h bits the west still unread.
    # Project both words by one at each descent and merge identical projected rows.
    codes = [(w << h) | f for w,f in zip(west,flags)]
    def project(x):
        return (x >> 1) & ~(1 << (h-1))
    seen = 0

    @lru_cache(maxsize=100000)
    def best(state):
        nonlocal seen
        seen += 1
        if seen > limit:
            raise OverflowError
        if len(state) < 2 or max(state) < (1 << h):
            return len(state) > 0,0
        halves = [[],[]]
        for a in state:
            halves[(a >> h) & 1].append(a)
        def sub(side,need):
            return best(frozenset(project(a) for a in side if not need or a&1))[0]
        # One entire side must be visible, including in the one-sided case.
        return max((sub(halves[b],True)+sub(halves[1-b],False),b) for b in (0,1))

    def recover(index):
        count,side = best(frozenset(index.values()))
        if count < 2:
            return list(index)[:count]
        out = []
        for b in (0,1):
            keep = {i:project(a) for i,a in index.items()
                    if (a>>h)&1 == b and (b != side or a&1)}
            out.extend(recover(keep))
        assert len(out) == count
        return out
    try:
        subset = recover(dict(enumerate(codes)))
    except OverflowError:
        return dict(unknown=True,states=seen)
    finally:
        best.cache_clear()

    def validate(group,d):
        if len(group)<2:
            return
        assert d<h
        sides = [[i for i in group if (west[i]>>d)&1 == b] for b in (0,1)]
        assert any(all((flags[i] >> d)&1 for i in part) for part in sides)
        for part in sides:
            validate(part,d+1)
    validate(subset,0)
    assert len(set(trace[i] for i in subset)) == len(subset)
    return dict(size=len(subset),states=seen,
                index_digest=hashlib.sha256(json.dumps(subset).encode()).hexdigest())


def tree_control(west,flags,trace,h):
    n = 12
    def compatible(i,j):
        d = (west[i]^west[j]) & -(west[i]^west[j])
        return (flags[i] | flags[j]) & d
    size = max(sub.bit_count() for sub in range(1<<n) if all(
        compatible(i,j) for i,j in combinations([i for i in range(n) if sub>>i & 1],2)))
    assert branching(west[:n],flags[:n],trace[:n],h)['size'] == size
    return size


def measure(rows,h,start):
    west,black,visible,trace = zip(*rows)
    whites = [v^b for v,b in zip(visible,black)]
    result = dict(n=len(rows),distinct_traces=len(set(trace)),opportunities=h*len(rows))
    for key,words in [('black',black),('visible',visible),('forced_white',whites)]:
        out = result[key] = references(west,words,trace,h,start)
        out['total'] = sum(w.bit_count() for w in words)
        if key != 'forced_white':
            out['brute12'] = tree_control(west,words,trace,h)
            out['branching'] = branching(west,words,trace,h)
    return result


if __name__ == '__main__':
    h,n = 16,65536
    data = dict(local=local_tests(),width=h)
    rows = seed_rows(n,h)
    for name,start,end in [('all',0,n),('first',0,n//2),('last',n//2,n)]:
        data[name] = measure(rows[start:end],h,start)
    print(json.dumps(data,indent=2))
