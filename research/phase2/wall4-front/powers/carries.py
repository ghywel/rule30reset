"""Check dyadic column forms by exact carry graphs. No seed cutoff.
Bit zero is site -1. Bit one is the hidden centre.
"""
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'bridges'))
from branch_budget import components

FORMS = {
    "four": (10, 7, -1),
    "three": (87, 147, -12),
    "two": (-93, -72, 6),
    "five": (-144, -264, 24),
}


def tick(row, width):
    """Unrestricted exterior on both sides of the observed interval."""
    mask = (1 << width) - 1
    return sorted({(((row << 1) | left) ^ (row | (row >> 1) |
                   (right << (width-1)))) & mask for left in (0, 1) for right in (0, 1)})


def build(width, form):
    rows = 1 << width
    a,b,c = form
    lo = sum(min(0,x) for x in form)
    hi = sum(max(0,x) for x in form)
    # Integer code = width low bits, higher component = carry minus lo.
    g = {}
    for row in range(rows):
        digit = a*(row & 1) + b*((row >> 2) & 1) + c*((row >> 3) & 1)
        possible = tick(row, width)
        for m in range(lo,hi+1):
            new = 2*m-digit
            g[(m-lo)*rows+row] = (
                [(new-lo)*rows+s for s in possible] if lo <= new <= hi else [])
    return g, lo


def classify(g, part, width):
    # All internal edges advance the phase by one modulo the gcd of cycle lengths.
    root = min(part)
    depths, stack = {root: 0}, [root]
    period, repeats = 0, 0
    while stack:
        u = stack.pop()
        for v in g[u]:
            if v not in part:
                continue
            repeats += int((u^v) & 2 == 0)
            if v not in depths:
                depths[v] = depths[u]+1
                stack.append(v)
            period = gcd(period,depths[u]+1-depths[v])
    assert period and len(depths)==len(part)
    changes, first = 0, {}
    for u,d in depths.items():
        changes |= u ^ first.setdefault(d%period,u)
    fixed = [j-1 for j in range(width) if not changes & (1 << j)]
    label = "Jen" if len(fixed)>=2 else "alternating" if not repeats else "open"
    return label,len(part),period,repeats,fixed


def analyse(name, width):
    g,lo = build(width,FORMS[name])
    cyclic = [p for p in components(g) if len(p)>1 or any(u in g[u] for u in p)]
    result = sorted(classify(g,p,width) for p in cyclic)
    print(name, width, len(g), "cyclic", len(cyclic), "Jen",
          sum(r[0]=="Jen" for r in result), "remaining", [r for r in result if r[0]!="Jen"])
    return result


def returns():
    # Width 2d+2 determines both east readings at times 0..2d-1,
    # and the last kick at 2d+1. Every bit beyond this width is irrelevant.
    for d in range(2,6):
        words = set()
        for right in range(1 << (2*d+2)):
            row = right
            kicks = []
            l = r = v = 0
            for t in range(2*d+2):
                if t%2:
                    kicks.append(row & 1)
                if t<2*d:
                    l = 2*l + (1 if t%2==0 else 1-(row&1))
                    r = 2*r + (row&1)
                    v = 2*v + ((row>>1)&1)
                row = ((row<<1) | (1-t%2)) ^ (row | (row>>1))
                if t==0:
                    exception = (row & 31) == 1
            if kicks == [1]+[0]*(d-1)+[1]:
                words.add((l,r,v,exception))
        print(d,sorted(words))
        for l,r,v,exception in words:
            if exception:
                continue
            for e,(name,constant,factor) in enumerate([
                ("two",97,3),("three",-242,3),("four",-20,1),("five",208,3)],2):
                a,b,c = FORMS[name]
                scale = 2 if e in (3,4) else 1
                assert constant*(4**d-1)+scale*(a*l+b*r+c*v) == factor*4**(d-1)*(d==e)


if __name__=="__main__":
    returns()
    for name in FORMS:
        for width in range(4,11):
            report = analyse(name,width)
            if all(r[0]!="open" for r in report):
                break
