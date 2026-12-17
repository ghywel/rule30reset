"""Reproduce the finite inverse checks and compare forecasts to the R230 samples."""
from itertools import product
from fractions import Fraction
from collections import Counter
import json
import replay
from forecast import neg
from east import PERIOD, LOSS, RATIONAL, forecast_runs, match, next_distance

assert __debug__


def preimages(y):
    # F(x)_i = x_{i-1} XOR (x_i OR x_{i+1}), with x_0=1.
    for a,b in product((0,1),repeat=2):
        x = [a,b]
        for v in reversed(y):
            x.insert(0,v ^ (x[0] | x[1]))
        if x[0]:
            yield tuple(x[1:])


def repeat(i,n):
    return tuple(int(c) for c in (PERIOD[i]*(n+1))[:n])


def inverse_tests():
    tests = 0
    for i in range(1,6):
        p = len(PERIOD[i])
        x = (1,) + repeat(i,p+1)
        assert x[p] == 1
        assert tuple(x[j-1] ^ (x[j] | x[j+1]) for j in range(1,p+1)) == repeat(i-1,p)
        assert Fraction(neg(int(PERIOD[i],2)),(-2)**p-1) == Fraction(*RATIONAL[i])
        for m in range(1,p+1):
            options = list(preimages(repeat(i-1,m+LOSS[i])))
            assert options and all(v[:m] == repeat(i,m) for v in options), (i,m,options)
            tests += 1
    assert not list(preimages((1,1,0)))
    limits = {}
    for r in range(6,9):
        possible = []
        for n in range(19):
            pool = {(0,)*n}
            for _ in range(r):
                pool = {v for y in pool for v in preimages(y)}
            if pool:
                possible.append(n)
                first = min(pool)
        assert possible == list(range(len(possible))) and len(possible) <= 18
        bits = ''.join(map(str,first))
        assert next_distance(r,int(bits,2),len(bits)) == len(possible)
        limits[r] = dict(max_distance=len(possible),witness=bits)
    return dict(partial_periods=tests,black=limits)


stats = Counter()


def extra(w,e,t,h=6,*,cut=None,trace=None,reference=None):
    lengths = forecast_runs(w,e,t)
    if trace is None:
        x = (w << t) | e
        trace = []
        for i in range(sum(lengths)+1):
            trace.append((x >> (t+i)) & 1)
            x = replay.evolve(x)
    assert replay.runs(trace)[:len(lengths)] == list(lengths), (t,lengths,replay.runs(trace)[:4])
    if lengths:
        assert len(lengths) == 4-(w&1)
        if w & 1 and lengths[0] <= 5:
            i = lengths[0]
            l = match(neg(e),t,i)
            bits = tuple(int(c) for c in format(e,'0%db'%t)) if t else ()
            assert bits[:l]+(0,)*max(0,l-t)==repeat(i,l)
            assert (bits[l] if l<t else 0)!=repeat(i,l+1)[-1]
    stats[len(lengths)] += 1
    return lengths


if __name__ == '__main__':
    result = inverse_tests()
    replay.check = extra
    for name,fn in [('short',replay.all_rows),('long',replay.long_runs),('seed',replay.seed_ages)]:
        stats.clear()
        data = fn()
        result[name] = dict(counts=dict(stats),examples=data.get('records'))
    print(json.dumps(result,indent=2))
