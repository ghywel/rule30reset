"""Replay the R319 block averages on the saved, hash-verified Rule 30 records."""
from hashlib import sha256
from pathlib import Path
from sys import argv
import math
import numpy as np

DIGESTS = {
    "extend.cols": "5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604",
    "rows.bin": "bf90c242a61938d2d377764035353a7cf8e6df1979b858d0035a538828876b22",
    "seed.quad": "643332e300bb4c345bed3af980fff6aa2ac4d2dbe5b93da4047bcf9972d392e9",
    "ctrl1.quad": "b6af3472a6131d05a18a988d593f995d7579f7c7f8b6566f9625aa143cf5873f",
    "ctrl2.quad": "72eb379e6d08049798ae857b293d65e93b11a2ad9f9bd2b71f188ed5eeb2b007",
}


def load(folder, name, dtype='i1'):
    b = (Path(folder)/name).read_bytes()
    if sha256(b).hexdigest() != DIGESTS[name]:
        raise ValueError(name)
    return np.frombuffer(b, dtype=dtype)


def prefix(x):
    return np.cumsum(np.r_[0, x], dtype=np.int64)


def areas(x, y):
    # Twice signed polygon area. The close to the origin contributes zero.
    a, b = prefix(x), prefix(y)
    return a, b, prefix(a[:-1]*y - b[:-1]*x)


def blocks(sums, m):
    a, b, c = (s[::m] for s in sums)
    x, y = np.diff(a), np.diff(b)
    area = np.diff(c) - a[:-1]*y + b[:-1]*x
    return x, y, area


def survival(x, report):
    # All overlapping starts with enough followup. Compare to each own start.
    s = prefix(x)
    top = s[1:]
    low = s[1:]
    for k in range(17):
        m = 1 << k
        if k >= 2 and k % 2 == 0:
            theory = math.exp(math.lgamma(m+1)-2*math.lgamma(m//2+1)-m*math.log(2))
            up = np.mean(top <= s[:len(top)])
            down = np.mean(low >= s[:len(low)])
            print(f"passage {report} {m} {len(top)} {up:.7f} {down:.7f} {theory:.7f}")
        if k < 16:
            top = np.maximum(top[:-m], top[m:])
            low = np.minimum(low[:-m], low[m:])


def pair(x, y, label, detailed=True):
    assert len(x) == len(y)
    # Use common block starts in both conventions, leaving one sample for y(t+1).
    n = len(x)-1
    raw = areas(x[:-1], y[:-1])
    aligned = areas(x[:-1], y[1:])
    gate = (x[:-1] == y[1:]).astype(np.int8)
    # Counts 1011, 1101 in the agreement process.
    code = 8*gate[:-3]+4*gate[1:-2]+2*gate[2:-1]+gate[3:]
    cnt = np.bincount(code, minlength=16)
    same = np.mean(x*y)
    fwd = np.mean(x[:-1]*y[1:])
    rev = np.mean(x[1:]*y[:-1])
    curr = (fwd-rev)/2
    print(f"pair {label} {len(x)} {x.mean():.7f} {same:.7f} {fwd:.7f} {rev:.7f} {curr:.7f} {gate.mean():.7f} {cnt[11]} {cnt[13]} {(cnt[11]-cnt[13])/len(code):.7f}")
    # Identity for every prefix, even when the input is not a Rule 30 pair.
    lhs = raw[2]-aligned[2]
    rhs = prefix(x[:-1]*(y[:-1]+y[1:]))-raw[0]*(y[0]+y)
    assert np.array_equal(lhs, rhs)
    del lhs, rhs, gate, code
    if detailed:
        survival(x, label)
    changes=prefix(x[:-1]*(y[:-1]+y[1:]))
    for k in (range(2,17,2) if detailed else [8]):
        m = 1 << k
        u, v, a = blocks(raw,m)
        w, z, b = blocks(aligned,m)
        assert np.array_equal(w,u)
        assert np.array_equal(a-b, np.diff(changes[::m]) -
                              u*(y[::m][:-1]+y[::m][1:]))
        ux = u.astype(float)/math.sqrt(m)
        vy = v.astype(float)/math.sqrt(m)
        sumvar = np.mean((ux+vy)**2)
        diffvar = np.mean((ux-vy)**2)
        # e^{2iA/m} for the aligned, drift-free characteristic function.
        char = np.exp(1j*b/m).mean()
        print(f"block {label} {m} {len(u)} {np.mean(ux**2):.6f} {np.mean(ux**4):.6f} {sumvar:.6f} {diffvar:.6f} {a.mean()/(2*m):.6f} {b.mean()/(2*m):.6f} {char.real:.6f} {char.imag:.6f}")
    # A scalar reference and reversal control.
    last = min(257, n)
    score = lambda u,v: sum(int(u[i])*int(v[j])-int(v[i])*int(u[j]) for j in range(last) for i in range(j))
    a = score(x,y)
    assert a == raw[2][last] == -score(x[:last][::-1], y[:last][::-1])
    assert a == -score(y,x)


def main(orbit, quad):
    raw = load(orbit, 'extend.cols').reshape(-1,4)
    assert len(raw)==12583168 and np.all(raw[:,3] == 10)
    c, w, e = (np.ascontiguousarray(raw[:,j]-48) for j in range(3))
    del raw
    assert np.array_equal(c[1:], w[:-1]^(c[:-1]|e[:-1]))
    a, x, y = (2*t-1 for t in (w,c,e))
    h = w[:-1]*(1-c[:-1])*e[:-1]
    assert np.array_equal((a[:-1]+1)*(x[:-1]+x[1:]),-4*h)
    print("seed N black net sign fraction101")
    print(len(c),int(c.sum()),int(x.sum()),f"{h.mean():.7f}")
    print("spatial 101 and raw circulation: scale blocks variance rates about fair means")
    current2 = x[:-1]*y[1:]-y[:-1]*x[1:]
    for start,stop in [(0,len(h)), (len(c)-(1<<22),len(h))]:
        assert not np.any((h[:-3]==1)&(h[1:-2]==0)&((h[2:-1]==1)|(h[3:]==1)))
        for m in (16,64,256,1024,4096,16384,65536):
            ns = (stop-start)//m
            def totals(b):
                return b[start:start+ns*m].reshape(ns,m).sum(axis=1)
            marks = np.mean((totals(h)-m/8)**2)/m
            circ = np.mean((totals(current2)/2+m/4)**2)/m
            print(f"rates {start} {m} {ns} {marks:.6f} {circ:.6f}")
    print("pair name N bias simultaneous east_later west_later raw_current gate_fraction 1011 1101 difference")
    print("passage name m windows survive_up survive_down fair")
    print("block name m blocks E[X²]/m E[X⁴]/m² sum_power difference_power area/m aligned_area/m aligned_cf2_re im")
    n = 1 << 22
    for j in range(3):
        lo = len(c)-(3-j)*n
        pair(x[lo:lo+n], y[lo:lo+n], ['early','middle','last'][j])
    pair(x,y,'seed')
    pair(a,x,'west',False)
    pair(y,x,'swap',False)
    pair(x[::-1],y[::-1],'backwards',False)
    # 9-column independently generated orbit
    rows = load(orbit,'rows.bin','<u2')
    r = [((rows>>i)&1).astype(np.int8) for i in range(9)]
    for i in range(3,6):
        assert np.array_equal(r[i],(w,c,e)[i-3][:len(rows)])
    for d in range(1,9):
        g, f = 2*r[0]-1, 2*r[d]-1
        print(f"lag {d} {np.mean(g[:-d]*f[d:]):.7f} {np.mean(g[d:]*f[:-d]):.7f}")
    for name in ('seed','ctrl1','ctrl2'):
        q = load(quad,name+'.quad')
        u,v = 2*((q>>1)&1)-1,2*(q&1)-1
        if name=='seed':
            assert np.array_equal(x[:len(q)],u) and np.array_equal(y[:len(q)],v)
        pair(u,v,'quad_'+name)
    rng = np.random.Generator(np.random.PCG64(319))
    u,v = 2*rng.integers(0,2,(2,n),dtype=np.int8)-1
    pair(u,v,'coins')
    for label,z in [('alternation',np.tile(np.array([1,-1],dtype=np.int8),n//2)),
                    ('runs',np.tile(np.repeat(np.array([1,-1],dtype=np.int8),256),n//512))]:
        pair(z,z,label)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    main(*argv[1:])
