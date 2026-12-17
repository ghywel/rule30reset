"""claudeM5 (M288): independent checks of R235-R238. No code is shared with gptM5's scripts.
Run: python3 -I indep.py > out.json  (about 30 s; numpy needed).
Conventions: sites increase eastward, centre 0, west depth j = site -(j+1), black = 1.
Rule 30: new(i) = old(i-1) XOR (old(i) OR old(i+1)).
"""
import json, random, sys, time
import numpy as np

T0 = time.time()
N_AGES = 65536
EXTRA = 40           # ticks beyond the last age needed by the depth tests
WEST_BITS = 24
EAST_BITS = 24

# ---------- the single seed, big-int rows, bit k <-> site k - off ----------
def seed_windows(n):
    off = n + 2
    r = 1 << off
    cen, e1, west, east = [], [], [], []
    for t in range(n):
        cen.append((r >> off) & 1)
        e1.append((r >> (off + 1)) & 1)
        w = 0
        for j in range(WEST_BITS):            # depth j = site -(j+1)
            w |= ((r >> (off - (j + 1))) & 1) << j
        west.append(w)
        e = 0
        for j in range(EAST_BITS):            # east bit j = site j+1
            e |= ((r >> (off + j + 1)) & 1) << j
        east.append(e)
        # new bit k = old bit k-1 (site i-1) XOR (old bit k OR old bit k+1 (site i+1)); frame fixed
        r = (r << 1) ^ (r | (r >> 1))
    return cen, e1, west, east

def check_seed_frame():
    # compare with a direct small simulation on a list
    n = 40
    cen, e1, west, east = seed_windows(n)
    W = 2 * n + 5
    row = [0] * (2 * W + 1); row[W] = 1
    for t in range(n):
        assert cen[t] == row[W]
        assert e1[t] == row[W + 1]
        for j in range(min(WEST_BITS, W - 1)):
            assert (west[t] >> j) & 1 == row[W - j - 1]
        for j in range(min(EAST_BITS, W - 1)):
            assert (east[t] >> j) & 1 == row[W + j + 1]
        row = [row[i - 1] ^ (row[i] | row[i + 1]) if 0 < i < 2 * W else 0 for i in range(2 * W + 1)]
    return True

check_seed_frame()
cen, e1, west, east = seed_windows(N_AGES + EXTRA)
print('seed built', round(time.time() - T0, 1), 's', file=sys.stderr)
out = {}

# ---------- 1. census of (age, depth) arrivals, depths 0..15 ----------
D = 16
LANES = 1 << D
def lane(j):  # cell +j (1..D) of completion r is bit (j-1) of r
    bits = ((np.arange(LANES, dtype=np.uint32) >> (j - 1)) & 1).astype(np.uint8)
    return int.from_bytes(np.packbits(bits, bitorder='little').tobytes(), 'little')
FULL = (1 << LANES) - 1
LANE = [lane(j) for j in range(1, D + 1)]

black = forced = ambiguous = 0
cls = np.zeros((N_AGES, D), dtype=np.uint8)   # 1 black, 2 forced white, 3 ambiguous
for s in range(N_AGES):
    cells = LANE[:]
    mask = FULL
    for t in range(D):
        c = cen[s + t]
        g = FULL if c else cells[0]
        if c:
            cls[s, t] = 1; black += 1
        else:
            live = g & mask
            if live == 0 or live == mask:
                cls[s, t] = 2; forced += 1
            else:
                cls[s, t] = 3; ambiguous += 1
        obs = c | e1[s + t]
        mask &= g if obs else (FULL ^ g)
        assert (mask >> (east[s] & (LANES - 1))) & 1, (s, t)   # the seed's own east survives
        left = FULL if c else 0
        new = []
        for i in range(len(cells) - 1):
            l = left if i == 0 else cells[i - 1]
            new.append(l ^ (cells[i] | cells[i + 1]))
        cells = new
    if s % 8192 == 0:
        print('census', s, round(time.time() - T0, 1), file=sys.stderr)
out['census'] = dict(black=black, forced_white=forced, ambiguous=ambiguous)
print('census', out['census'], file=sys.stderr)

# halves and references
def ref_counts(ages):
    seen = {k: [set() for _ in range(D)] for k in ('black', 'visible', 'white')}
    for s in ages:
        w = west[s]
        for d in range(D):
            key = w & ((1 << (d + 1)) - 1)     # first d bits + the differing bit d
            k = cls[s, d]
            if k == 1:
                seen['black'][d].add(key); seen['visible'][d].add(key)
            elif k == 2:
                seen['visible'][d].add(key); seen['white'][d].add(key)
    res = {}
    for kind in ('black', 'visible'):
        res[kind] = sum(all(((r ^ (1 << d)) & ((1 << (d + 1)) - 1)) in seen[kind][d] for d in range(D))
                        for r in range(1 << D))
    whites = [r for r in range(1 << D)
              if all(((r ^ (1 << d)) & ((1 << (d + 1)) - 1)) in seen['white'][d] for d in range(1, D))]
    res['white_1_15'] = len(whites)
    res['white_refs'] = [''.join(str((r >> j) & 1) for j in range(D)) for r in whites]
    return res
out['refs_all'] = ref_counts(range(N_AGES))
print('refs', {k: v for k, v in out['refs_all'].items() if k != 'white_refs'}, file=sys.stderr)

# the quoted white-only reference and its first ages
ref = '1010100110010000'
r = int(ref[::-1], 2)
ages = []
for d in range(1, D):
    want = (r ^ (1 << d)) & ((1 << (d + 1)) - 1)
    first = next((s for s in range(N_AGES) if (west[s] & ((1 << (d + 1)) - 1)) == want and cls[s, d] == 2), None)
    ages.append(first)
out['white_ref_first_ages'] = dict(ref=ref, ages=ages)

# ---------- 2. three_bits at K=9, exhaustive over the cone ----------
def run_centre(row_bits, lo, ticks):
    """row_bits: dict site->bit for sites lo..hi; returns centre readings 0..ticks"""
    hi = max(row_bits)
    row = [row_bits.get(i, 0) for i in range(lo, hi + 1)]
    base = lo
    res = [row[-base]]
    for _ in range(ticks):
        row = [row[i - 1] ^ (row[i] | row[i + 1]) for i in range(1, len(row) - 1)]
        base += 1
        res.append(row[-base])
    return res

def stripe_row(K, digits, centre, eastbits, far=None):
    b = {}
    for j in range(K):
        b[-(j + 1)] = 1 - (j % 2)          # depth j black iff j even
    for k, v in enumerate(digits):
        b[-(K + k + 1)] = v
    b[0] = centre
    for j, v in enumerate(eastbits):
        b[j + 1] = v
    if far:
        for k, v in enumerate(far):
            b[-(K + len(digits) + k + 1)] = v
    return b

ok = True
for abc in range(8):
    a, bb, c = (abc >> 2) & 1, (abc >> 1) & 1, abc & 1
    for comp in range(1 << 13):
        centre = comp & 1
        eb = [(comp >> (k + 1)) & 1 for k in range(12)]
        rb = stripe_row(9, [a, bb, c], centre, eb)
        rd = run_centre(rb, -12, 12)
        if (rd[10], rd[11], rd[12]) != (a, int(a == bb), a ^ c):
            ok = False
out['three_bits_exhaustive'] = ok

# table vs first seed ages with these twelve western bits
tbl = {}
for abc in range(8):
    a, bb, c = (abc >> 2) & 1, (abc >> 1) & 1, abc & 1
    word = [1, 0, 1, 0, 1, 0, 1, 0, 1, a, bb, c]
    key = sum(v << j for j, v in enumerate(word))
    s = next(s for s in range(N_AGES) if west[s] & 0xFFF == key)
    tbl['%d%d%d' % (a, bb, c)] = dict(age=s, centre=[cen[s + 10], cen[s + 11], cen[s + 12]],
                                      predicted=[a, int(a == bb), a ^ c])
out['three_bits_seed'] = tbl

# ---------- 3. the code law, random completions ----------
rng = random.Random(30)
def code_table(K, h, samples, extra_out=0):
    """map from h-digit words to output words of length h+extra_out; detect east dependence"""
    table, dep = {}, 0
    H = h + extra_out
    for wd in range(1 << h):
        digits = [(wd >> k) & 1 for k in range(h)]
        outs = set()
        for _ in range(samples):
            centre = rng.getrandbits(1)
            eb = [rng.getrandbits(1) for _ in range(K + H + 1)]
            far = [rng.getrandbits(1) for _ in range(extra_out + 2)]
            rb = stripe_row(K, digits, centre, eb, far)
            rd = run_centre(rb, -(K + h + extra_out + 2), K + H)
            outs.add(tuple(rd[K + 1:K + H + 1]))
        if len(outs) > 1:
            dep += 1
        table[wd] = outs
    return table, dep

for (K, m, h, n) in [(9, 1, 3, 400), (16, 2, 7, 120), (23, 3, 11, 12)]:
    t, dep = code_table(K, h, n)
    outsets = [next(iter(v)) for v in t.values()]
    bij = len(set(outsets)) == (1 << h)
    tri = True
    for w1 in range(1 << h):
        for w2 in range(1 << h):
            if w1 == w2: continue
            first_in = min(k for k in range(h) if ((w1 ^ w2) >> k) & 1)
            o1, o2 = next(iter(t[w1])), next(iter(t[w2]))
            first_out = min(k for k in range(h) if o1[k] != o2[k])
            tri &= first_in == first_out
    out['code_K%d_h%d' % (K, h)] = dict(east_dependent_words=dep, bijective=bij, first_diff_matches=tri, samples=n)
    print('code', K, h, dep, bij, tri, round(time.time() - T0, 1), file=sys.stderr)

# one digit more than the law allows: does the last output depend on the east?
for (K, h) in [(9, 4), (16, 8)]:
    t, dep = code_table(K, h, 300 if K == 9 else 80)
    out['beyond_K%d_h%d' % (K, h)] = dict(east_dependent_words=dep, words=1 << h)

# ---------- 4. doubling law ----------
def exact_table(K, h, samples=150):
    t, dep = code_table(K, h, samples)
    assert dep == 0, (K, h)
    return {w: next(iter(v)) for w, v in t.items()}
dbl = {}
base3 = exact_table(9, 3)
dbl['h3'] = {K: exact_table(K, 3) == base3 for K in (10, 11, 12, 13, 14, 15, 16, 17, 25, 33)}
base2 = exact_table(9, 2)
dbl['h2'] = {K: exact_table(K, 2) == base2 for K in (10, 11, 12, 13, 17)}
out['doubling'] = {k: {str(a): b for a, b in v.items()} for k, v in dbl.items()}

# ---------- 5. the four-row example ----------
rows = [6046, 2328, 1893, 2269]
pre = '11010110010011'
four = []
for s in rows:
    bits = ''.join(str((west[s] >> j) & 1) for j in range(19))
    four.append(dict(age=s, depths0_13=bits[:14], depths14_18=bits[14:19]))
ref_bits = four[-1]['depths0_13'] + four[-1]['depths14_18']
deps = []
for f in four[:-1]:
    full = f['depths0_13'] + f['depths14_18']
    deps.append(next(k for k in range(19) if full[k] != ref_bits[k]))
out['four_rows'] = dict(rows=four, shared_prefix_ok=all(f['depths0_13'] == pre for f in four), departures=deps)

# ---------- 6. small forcing words on the seed ----------
def first_age(word):
    key = sum(int(ch) << j for j, ch in enumerate(word))
    m = (1 << len(word)) - 1
    return next(s for s in range(N_AGES) if west[s] & m == key)
fw = {}
for word, tick in [('01010100', 8), ('01010101', 8), ('101001000111', 12)]:
    s = first_age(word)
    fw[word] = dict(first_age=s, centre=cen[s + tick])
out['forcing_examples'] = fw

# ---------- 7. forcing-word counts, lengths 0..13, exhaustive bit-parallel ----------
def forcing_count(d):
    lanes = 1 << (d + 1)               # completion: centre (bit 0) and east +1..+d (bits 1..d)
    full = (1 << lanes) - 1
    def ln(k):
        bits = ((np.arange(lanes, dtype=np.uint32) >> k) & 1).astype(np.uint8)
        return int.from_bytes(np.packbits(bits, bitorder='little').tobytes(), 'little')
    cl = [ln(k) for k in range(d + 1)]  # site 0..d
    n_black = n_white = 0
    for w in range(1 << d):
        row = [full if (w >> (d - 1 - i)) & 1 else 0 for i in range(d)] + cl  # sites -d..d
        for _ in range(d):
            row = [row[i - 1] ^ (row[i] | row[i + 1]) for i in range(1, len(row) - 1)]
        v, = row
        if v == full: n_black += 1
        elif v == 0: n_white += 1
    return n_black, n_white
fc = {}
for d in range(0, 16):
    fc[d] = forcing_count(d)
    print('forcing', d, fc[d], round(time.time() - T0, 1), file=sys.stderr)
out['forcing_counts'] = {str(k): v for k, v in fc.items()}

print('seconds', round(time.time() - T0, 1), file=sys.stderr)
print(json.dumps(out, indent=1))
