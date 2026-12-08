"""Single-flip certificates for the next-colour error, exactly on every fair cone (claudeCloud, K136).

Ring of width 2t+2: bit i is site i (i = 0..t); bit width-1-k is site -1-k.  The observer has the
pair word through tick t-1 (equivalently the whole western past) and forecasts the centre at t.
A source j > 0 *first arrives* on input u when flipping j keeps the past and changes the answer.
D(u) is the number of such sources.  Each arrival pairs u with u^j inside one past fibre, with
opposite answers, so the forecast errs on exactly one of the two.

Every column below is a lower bound on 2e, twice the least error probability, except ED, ED2,
touched and eta:
  S44_fixed   max_j P(arrival from j)                                  (S44, one source)
  mult        (ED)^2 / (2 ED2 - ED)                                     (K136, all sources, Lean)
  adaptive    sum over past words of max_j P(word, arrival from j)     (I443)
  mult_fibre  the K136 bound applied inside each past fibre, summed
  best_fibre  the larger of the two inside each fibre, summed
  endpoint    2 * sum over fibres of min(#touched answer-0 inputs, #touched answer-1 inputs)
  2e          the truth; eta is the next-colour conditional entropy in bits
touched = P(D >= 1) bounds every single-flip certificate, since each certified error is touched.

usage: arrival_certificates.py TMAX [TMIN]
"""
import sys
import numpy as np

def evolve(row, width):
    mask = (1 << width) - 1
    left = ((row << 1) & mask) | (row >> (width - 1))
    right = (row >> 1) | ((row & 1) << (width - 1))
    return left ^ (row | right)

def run(t):
    width = 2 * t + 2
    size = 1 << width
    inputs = np.arange(size, dtype=np.uint32)
    row = inputs.copy()
    word = np.zeros(size, dtype=np.uint64)
    for _ in range(t):
        word = (word << np.uint64(2)) | (((row >> (width - 1)) & 1).astype(np.uint64) << np.uint64(1)) \
               | (row & 1).astype(np.uint64)
        row = evolve(row, width)
    answer = (row & 1).astype(np.uint8)
    del row
    uw, inv = np.unique(word, return_inverse=True)
    nf = len(uw)
    D = np.zeros(size, dtype=np.int32)
    fmax = np.zeros(nf)
    fixed = 0.0
    for j in range(1, t + 1):
        rival = inputs ^ np.uint32(1 << j)
        hit = (word == word[rival]) & (answer != answer[rival])
        D += hit
        fixed = max(fixed, hit.mean())
        fmax = np.maximum(fmax, np.bincount(inv, weights=hit, minlength=nf))
        del rival, hit
    ED = D.mean(); ED2 = (D.astype(np.int64) ** 2).mean()
    n = np.bincount(inv, minlength=nf).astype(np.float64)
    n1 = np.bincount(inv, weights=answer, minlength=nf)
    n0 = n - n1
    err2 = 2 * np.minimum(n0, n1).sum() / size
    with np.errstate(divide='ignore', invalid='ignore'):
        p = n1 / n
        hb = -(np.where(p > 0, p * np.log2(np.where(p > 0, p, 1)), 0)
               + np.where(p < 1, (1 - p) * np.log2(np.where(p < 1, 1 - p, 1)), 0))
    eta = (n * hb).sum() / size
    sD = np.bincount(inv, weights=D, minlength=nf)
    sD2 = np.bincount(inv, weights=D.astype(np.float64) ** 2, minlength=nf)
    ok = sD > 0
    mf = np.zeros(nf)
    mf[ok] = sD[ok] ** 2 / (2 * sD2[ok] - sD[ok])
    touched = D > 0
    t0 = np.bincount(inv, weights=touched & (answer == 0), minlength=nf)
    t1 = np.bincount(inv, weights=touched & (answer == 1), minlength=nf)
    return dict(t=t, ED=ED, ED2=ED2, touched=touched.mean(), fixed=fixed,
                mult=ED * ED / (2 * ED2 - ED) if ED > 0 else 0.0,
                adaptive=fmax.sum() / size, mult_fibre=mf.sum() / size,
                best_fibre=np.maximum(mf, fmax).sum() / size,
                endpoint=2 * np.minimum(t0, t1).sum() / size, err2=err2, eta=eta,
                counts=(int(round(fixed * size)), int(round(fmax.sum())), int(np.minimum(n0, n1).sum()), size))

T = int(sys.argv[1]); T0 = int(sys.argv[2]) if len(sys.argv) > 2 else 1
cols = ["t", "ED", "ED2", "touched", "S44_fixed", "mult", "adaptive", "mult_fibre", "best_fibre",
        "endpoint", "2e", "eta", "counts(fixed,adaptive,errors,cones)"]
print("\t".join(cols))
for t in range(T0, T + 1):
    r = run(t)
    vals = [r['ED'], r['ED2'], r['touched'], r['fixed'], r['mult'], r['adaptive'], r['mult_fibre'],
            r['best_fibre'], r['endpoint'], r['err2'], r['eta']]
    print(str(t) + "\t" + "\t".join(f"{v:.6f}" for v in vals) + "\t" + ",".join(map(str, r['counts'])), flush=True)
