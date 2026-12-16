"""A scalar stream to two cells. Independent of the previous mark reader."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'aggregate'))
from blocks import low
from bands import band


def rounded(n):
    """R206 rounding budget, but the band supplier returns no isolated mark.

    Return only the six-bit number in fixed physical orientation. Uses
    rows 0..n-1 to generate bands, so this is not an asymptotic shortcut.
    """
    if n < 5:
        raise ValueError('six-place window begins at tick 5')
    s = max(0, n - 6 - n.bit_length())
    size = 1 << (n + 1)
    modulus = size >> s
    total = ((pow(3, n, size) - low(n)) >> s) % modulus
    row, w = 1, 2*3**(n-1)
    for t in range(n):
        top = min(2*t+1, n)
        cut = min(top, max(0, n-6-(n*w-1).bit_length()))
        upper = band(row, cut, top) + low(cut) + (1 << cut) - 1
        total = (total - ((w*upper + (1 << s)-1) >> s)) % modulus
        if t+1 < n:
            row = (row ^ ((row << 1) | (row << 2))) % (1 << n)
            w //= 3
    q = total >> (n-5-s)
    return (30-q) % 64 if n%2 else q


def commands(q):
    """Components are '0', '1', 'K' (keep) or 'F' (flip)."""
    assert 0 <= q < 64
    c = 'F' if q == 31 else 'K' if q == 63 else str(q//32)
    e = 'F' if q%32 == 15 else 'K' if q%32 == 31 else str(1-(q//16)%2)
    return c+e


def step(op, old):
    return old if op == 'K' else 1-old if op == 'F' else int(op)


def read(ops, initial):
    ans = []
    for op in ops:
        initial = step(op, initial)
        ans.append(initial)
    return ans


def check():
    from itertools import product
    # Each edge input can round either way. Direct local check over all parents.
    def rule(a,b,c):
        return a ^ (b | c)
    def tick(bits):
        return [rule(*bits[j:j+3]) for j in range(len(bits)-2)]
    def pack(bits):
        return sum((b ^ (j%2)) << (len(bits)-j-1) for j,b in enumerate(bits))
    seen = set()
    for u in product(range(2), repeat=8):
        v = tick(u)
        for offset in (0,1):
            ops = commands((pack(v)-offset) % 64)
            seen.add(ops)
            for i,op in enumerate(ops):
                assert step(op,u[i+1]) == v[i]
                if op == 'F':
                    assert tick(v)[i] == tick(v)[i+1]
    print('512 local readings',sorted(seen))
    # With fewer places, even knowing the full previous measured pair might fail.
    for width,keep in [(4,1),(5,2)]:
        outputs = {}
        for u in product(range(2),repeat=width+2):
            v = tick(u)
            for offset in (0,1):
                key = u[1:keep+1], (pack(v)-offset) % (1<<width)
                outputs.setdefault(key,{}).setdefault(tuple(v[:keep]),u)
        bad = [(k,v) for k,v in outputs.items() if len(v)>1]
        print('ambiguous inputs at width', width, len(bad), bad[:1])
    # Up to 512 with independent arbitrary-width row evolution as the oracle.
    row = [1]
    direct = []
    Q = []
    for t in range(513):
        c = row[t]
        e = row[t+1] if t else 0
        direct.append((c,e))
        if t >= 5:
            q = rounded(t)
            v = pack(row[t:t+6])
            assert (v-q)%64 in (0,1)
            Q.append(q)
        else:
            Q.append(None)
        row = tick([0,0]+row+[0,0])
    ops = ['..' if q is None else commands(q) for q in Q]
    print('tick, normalized reading, commands, true pair')
    for t in (44,45,66,67):
        print(t,Q[t],ops[t],direct[t])
    for i in (0,1):
        p = [s[i] for s in ops]
        actual = [a[i] for a in direct]
        assert read(p[5:],actual[4]) == actual[5:]
        flips = [t for t in range(5,513) if p[t]=='F']
        assert all(p[t+1] in '01' for t in flips if t<512)
        print('site',i,'flips',len(flips),'keeps',p.count('K'))
        for n in range(10,257):
            for old in (0,1):
                data = read(p[n//2:2*n],old)[n-n//2:]
                assert data == actual[n:2*n]
        print('measured excess at 32,64,128,256', [2*sum(actual[n:2*n])-n for n in (32,64,128,256)])
    print('all checks passed')


if __name__ == '__main__':
    check()
