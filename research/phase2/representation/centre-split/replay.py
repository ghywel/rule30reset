"""Registered checks in R230. Run with Python 3.10+ and assertions enabled."""
import json
from collections import Counter
from itertools import groupby
from forecast import (neg, mask, first, known_lengths, break_west, break_east,
                      after, distance, phase, gap, split, cap)

assert __debug__


def evolve(x):
    # Literal minterms 001, 010, 011 and 100. The rightmost site moves east.
    a, b, c = x, x << 1, x << 2
    return (~a & ~b & c) | (~a & b & ~c) | (~a & b & c) | (a & ~b & ~c)


def runs(bits):
    # Discard a last run not known to have ended.
    return [len(list(g)) for _, g in groupby(bits)][:-1]


def check(w, e, t, h=6, *, cut=None, trace=None, reference=None):
    pin = w & 1
    d = t - e.bit_length() + 1 if e else None
    assert distance(neg(e), t) == d
    r, word = after(w, e, t, h)
    forecast = known_lengths(w, d)
    assert (w or e) or (r is None and word == () and forecast == ())
    if not (w or e):
        return ()
    assert forecast[0] == r and r >= 1
    if cut is not None:
        p = split(w, e, t, cut)
        assert p.west() == neg(w) and p.first() == r
    if trace is None:
        row = (w << t) | e
        trace = []
        for i in range(max(32, sum(forecast)+1, r+h+1)):
            trace.append((row >> (t+i)) & 1)
            if i == r:
                reference = row
            row = evolve(row)
    assert runs(trace)[:len(forecast)] == list(forecast), (t, d, forecast, runs(trace)[:4])
    assert tuple(trace[r:r+h+1]) == word, (t, d, r, word)
    if reference is not None:
        west = (reference >> (t+r)) & mask(h+1)
        east = sum(((reference >> (t+r-i)) & 1) << (i-1)
                   for i in range(1, min(t+r,h)+1))
        assert break_west(w,r,d,h) == west, (t,d,r,'west',west)
        assert break_east(e,t,pin,r,d,h) == east, (t,d,r,'east',east)
    return forecast


def all_rows():
    seen = {}
    witness = None
    counts = Counter()
    for row in range(1 << 15):
        w, e = row >> 7, row & 127
        ans = check(w, e, 7, cut=gap(w))
        counts[len(ans)] += 1
        if w & 1 or not row:
            continue
        key = w, distance(neg(e),7)
        if witness is not None:
            continue
        trace = []
        y = row
        for i in range(32):
            trace.append((y >> (7+i)) & 1)
            y = evolve(y)
        three = runs(trace)[:3]
        if len(three)==3:
            if key in seen and seen[key][1] != three:
                prev, old = seen[key]
                assert old[:2] == three[:2]
                witness = [format(prev,'015b'), old, format(row,'015b'), three]
            else:
                seen[key] = (row, three)
    return dict(rows=sum(counts.values()), predicted_runs=dict(counts),
                white_same_west_and_D=witness)


def long_runs():
    # Choose cap type, force precisely r, then choose the exterior independently.
    counts = Counter()
    for r in [3,4,8,9,10,15,16,31,32,63,64,127,128,511,1024,4097]:
        for pin in (0,1):
            for D in (None,1,2,r-2,r-1,r,r+1,r+2,r+9):
                def template(j):
                    if pin:
                        return j%2 == 0
                    return D is not None and j>=D and (j%2 or j==D)
                match = sum(1<<j for j in range(r) if template(j))
                match |= int(not template(r))<<r
                t = r+24
                for tail in (0, 1, 17, 63, 99, 255):
                    w = match | (tail << (r+1))
                    e = 0 if D is None else (1 << (t-D)) | (tail*59 & mask(t-D))
                    assert first(neg(w),pin,D) == r
                    lengths = check(w, e, t)
                    assert lengths[0] == r
                    counts['black' if pin else 'white cap '+str(cap(pin,r,D)[0])] += 1
    return dict(rows=sum(counts.values()), patterns=dict(counts))


def seed_ages(n=65536):
    trace = []
    x = 1
    for t in range(n+256):
        trace.append((x >> t) & 1)
        x = evolve(x)
    x = 1
    guarantees = Counter()
    gaps = {}
    clock_checks = 0
    gap_counts = Counter()
    examples = {}
    records = {}
    for t in range(n):
        w, e = x >> t, x & mask(t)
        g = gap(w)
        c = w & 1
        d = distance(neg(e),t)
        # Forecast only sees the row. The look-ahead below is for verification.
        lengths = check(w,e,t,cut=g,trace=trace[t:t+128])
        r = lengths[0]
        guarantees[str(c)+'/'+str(len(lengths))] += 1
        gap_counts['no_gap' if g == 0 else 'before' if r < g else 'at' if r == g else 'past'] += 1
        if g:
            prefix = w >> (g+1)
            on = phase(prefix << 1)
            assert (on >> 1) == prefix
            assert on == phase((prefix << 1) | 1)
            assert ((w >> g) & 1) != (on & 1)
            if t < 256:
                z = x ^ (1 << (t+g))
                for j in range(g+1):
                    assert (((z >> (t+j)) & 1) != trace[t+j]) == (j == g)
                    z = evolve(z)
                clock_checks += 1
        if t in (16,32,64,128,256,512,1024,4096,16384,65535):
            gaps[t] = g
        label = 'black' if c else 'white'
        sample = [t,g,d,list(lengths),''.join(map(str,trace[t:t+sum(lengths)+1]))]
        if label not in records or r > records[label][3][0]:
            records[label] = sample
        if t>=8 and t<=128 and g and (
                (not c and r>=3 and lengths[1]>=3) or
                (not c and r>=g) or (c and len(lengths)==3 and r>=3)):
            if len(examples) < 12:
                examples[t] = [format(x,'0%db'%(2*t+1)), vars(split(w,e,t,g)), sample]
        x = evolve(x)
    return dict(ages=n, counts_by_pin_and_number_of_runs=dict(guarantees),
                first_break_relative_to_gap=dict(gap_counts), gap=gaps,
                on_cycle_substitutions=clock_checks, records=records, examples=examples)


if __name__ == '__main__':
    print(json.dumps(dict(exhaustive=all_rows(), long=long_runs(), seed=seed_ages()),
                     indent=2, ensure_ascii=False))
