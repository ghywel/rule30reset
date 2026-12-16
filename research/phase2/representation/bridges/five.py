"""Reference implementation of Five.lean and Shell.lean. Run python3 -B five.py."""
from itertools import product
from commands import step, read, low, band


def reading(n, width=5):
    """No previous 101. No target row. The cost of generating bands remains."""
    assert n >= width-1 and 2 <= width <= 6
    s = max(0, n-width-n.bit_length())
    size = 1 << (n+1)
    mod = size >> s
    z = ((pow(3, n, size)-low(n)) >> s) % mod
    row, weight = 1, 2*3**(n-1)
    for t in range(n):
        u = min(2*t+1,n)
        l = min(u,max(0,n-width-(weight*n-1).bit_length()))
        upper = band(row,l,u) + low(l) + (1 << l) - 1
        z = (z + ((-weight*upper) >> s)) % mod
        if t+1 < n:
            row = (row ^ ((row << 1) | (row << 2))) % (1 << n)
            weight //= 3
    q = z >> (n-width+1-s)
    return ((1 << (width-1))-2-q) % (1 << width) if n%2 else q


def label(q):
    """Instructions as a triple (centre, east if old centre 0, east if old centre 1)."""
    assert 0 <= q < 32
    c = 'F' if q == 15 else 'K' if q == 31 else str(q//16)
    e = '1F' if q%16 == 7 else 'K0' if q%16 == 15 else str(1-(q//8)%2)*2
    return c+e


def shell(n, labels, c_in=0, e_in=0):
    """Joint test on [n,3n). Start both readers with arbitrary colours."""
    assert 48 <= n and len(labels) >= 3*n
    c, e = c_in, e_in
    ans = []
    for t in range((n//3-1)//3, 3*n):
        op = labels[t]
        if t >= n//3:
            e = step(op[1+c], e)
        c = step(op[0], c)
        if t >= n:
            ans.append((c,e))
    return ans


def direct(ticks):
    row = [1]
    for t in range(ticks+1):
        yield row[t:t+5]
        pad = [0,0]+row+[0,0]
        row = [a^(b|c) for a,b,c in zip(pad,pad[1:],pad[2:])]


def pack(bits):
    v = 0
    for i,b in enumerate(bits):
        v = 2*v+(b^(i%2))
    return v


def verify():
    rows = list(direct(512))
    actual = [tuple((r+[0])[:2]) for r in rows]
    q = [None]*5+[reading(t) for t in range(5,513)]
    scalar = [pack(r) for r in rows]
    assert all((scalar[t]-q[t])%32 in (0,1) for t in range(5,513))
    alt = [None]*5+[(v-1 if v%8==0 else v)%32 for v in scalar[5:]]
    labels = [None]*5+list(map(label,q[5:]))
    print('alphabet',sorted(set(map(label,range(32)))))
    print('tick q label pair')
    for t in (44,45,66,67):
        print(t,q[t],labels[t],actual[t])
    for name,words in [('bands',labels),('ambiguous-first',[None]*5+list(map(label,alt[5:])))]:
        cmd = ['.']*5+[l[0] for l in words[5:]]
        print(name,'centre flips and keeps',cmd.count('F'),cmd.count('K'))
        for n in range(15,171):
            for first in (0,1):
                w = read(cmd[n//3:3*n],first)[n-n//3:]
                assert w == [x for x,_ in actual[n:3*n]]
        for n in range(48,171):
            for ini in product(range(2),repeat=2):
                got = shell(n,words,*ini)
                assert got == actual[n:3*n]
            for p in range(1,n//2+1):
                assert got[p:] != got[:-p]
    # Find a real seed pair of ages with equal parity and equal previous pair.
    # First use the prescribed band rounding. Then allow every one-bin enclosure.
    q4 = [None]*5+[reading(t,4) for t in range(5,513)]
    for flexible in (False, True):
        known = {}
        for t in range(5,513):
            v = scalar[t]//2
            assert (v-q4[t])%16 in (0,1)
            for z in ([v,(v-1)%16] if flexible else [q4[t]]):
                k = (t%2,actual[t-1],z)
                if k in known and actual[known[k]][0]!=actual[t][0]:
                    print('four-bit clash',flexible,k,known[k],t,actual[known[k]],actual[t])
                    break
                known[k]=t
            else:
                continue
            break
        else:
            print('no clash',flexible)
    # Find both escape types on actual short repeating centre segments.
    types = {}
    for t in range(5,480):
        for p in range(1,17):
            if actual[t][0] or actual[t+p][0] or actual[t][1]==actual[t+p][1]:
                continue
            if actual[t+1][0]!=actual[t+p+1][0]:
                continue
            def triple(s):
                c,e = actual[s]
                return (actual[s+1][0]^(c|e),c,e)
            types.setdefault(actual[t+1][0],(t,t+p,triple(t),triple(t+p)))
    print('white splits',types)
    print('checks passed')


if __name__ == '__main__':
    verify()
