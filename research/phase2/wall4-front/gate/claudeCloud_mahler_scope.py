"""claudeCloud_mahler_scope.py: an independent replay of I408's least common denominators, and their scope (ledger K117).

For a binary word b and an odd base q >= 3, read z = sum b_i 2^i / q^(i+1) in the reals and in the 2-adic integers.
After n digits, S_n = sum_{i<n} b_i 2^i q^(n-1-i).  A candidate is a/d, d odd, with
    q^n a - d S_n = 2^n k,   0 <= (q-2) k <= d            (real tail in [0, (2/q)^n/(q-2)], first n 2-adic digits fixed)
so with m = q^n and c = -S_n (2^n)^(-1) mod m:   H_n = least odd d >= 1 with (q-2) (c d mod m) <= d.   For q = 3 this is
I408's definition.  The least d is found from a Lagrange-reduced basis of the lattice {(d, c d - j m)}, enumerating
every lattice point in the triangle 0 <= (q-2) r <= d <= D for growing D; brute force over d confirms it at small n.

Parts: (a) the seed's heights at I408's six lengths; (b) controls: eight random words, Thue-Morse, an eventually
periodic word; (c) the same words in base 5; (d) on the seed's 96 ticks, the (preperiod, period) pairs excluded by the
height against those excluded by a direct lag mismatch; (e) which reduced denominators q can survive (I408's orbit test).
usage: python3 claudeCloud_mahler_scope.py"""
import json, math, random
from math import gcd, isqrt

def seed_centre(n):
    row = {0: 1}; out = []
    for t in range(n):
        out.append(row.get(0, 0))
        lo, hi = min(row) - 1, max(row) + 1
        row = {j: 1 for j in range(lo, hi + 1) if (row.get(j - 1, 0) ^ (row.get(j, 0) | row.get(j + 1, 0)))}
    return out

def reduce_basis(u, v):
    dot = lambda a, b: a[0]*b[0] + a[1]*b[1]
    while True:
        if dot(u, u) > dot(v, v): u, v = v, u
        k = (2*dot(u, v) + dot(u, u)) // (2*dot(u, u))          # nearest integer to <u,v>/<u,u>
        if k == 0: return u, v
        v = (v[0] - k*u[0], v[1] - k*u[1])

def height(bits, q):
    n = len(bits); m = q**n
    S = sum(b * 2**i * q**(n-1-i) for i, b in enumerate(bits))
    c = (-S * pow(2**n, -1, m)) % m
    u, v = reduce_basis((1, c), (0, m))
    det = abs(u[0]*v[1] - u[1]*v[0]); assert det == m
    D = max(4, isqrt(2*(q-2)*m))
    while True:
        best = None; best_even = None
        # all lattice points i*u + j*v with 0 < d <= D and 0 <= (q-2) r <= d: solve by Cramer bounds on (i, j)
        corners = [(0, 0), (D, 0), (D, D // (q-2) + 1)]
        ii = [(x*v[1] - y*v[0]) / (u[0]*v[1] - u[1]*v[0]) for x, y in corners]
        jj = [(u[0]*y - u[1]*x) / (u[0]*v[1] - u[1]*v[0]) for x, y in corners]
        for i in range(math.floor(min(ii)) - 1, math.ceil(max(ii)) + 2):
            for j in range(math.floor(min(jj)) - 1, math.ceil(max(jj)) + 2):
                d = i*u[0] + j*v[0]; r = i*u[1] + j*v[1]
                if 0 < d <= D and 0 <= (q-2)*r <= d:
                    if d % 2 and (best is None or d < best[0]): best = (d, r)
                    if d % 2 == 0 and (best_even is None or d < best_even[0]): best_even = (d, r)
        if best: break
        D *= 2
    d, k = best
    a = (d*S + 2**n * k) // m
    assert (d*S + 2**n * k) % m == 0 and gcd(a, d) == 1 and 0 <= m*a - d*S <= 2**n * d // (q-2) + 1
    return d, a, (best_even[0] if best_even and best_even[0] < d else None)

def brute(bits, q, limit):
    n = len(bits); m = q**n
    S = sum(b * 2**i * q**(n-1-i) for i, b in enumerate(bits))
    c = (-S * pow(2**n, -1, m)) % m
    for d in range(1, limit, 2):
        if (q-2) * ((c*d) % m) <= d: return d
    return None

res = {}
centre = seed_centre(98)
seed = [centre[t] ^ centre[t+1] for t in range(96)]
LENS = [16, 24, 32, 48, 64, 96]
I408 = {16: 7279, 24: 586579, 32: 84187557, 48: 274169748407, 64: 1962453635371573, 96: 113296965355013466391555}

# (a) the seed, base 3
res['seed_base3'] = []
for n in LENS:
    d, a, even = height(seed[:n], 3)
    res['seed_base3'].append(dict(n=n, H=d, a=a, smaller_even=even, matches_I408=(d == I408[n]),
                                  ratio=d / math.sqrt(2 * 3**n)))
res['brute_check'] = [brute(seed[:16], 3, 10**5) == res['seed_base3'][0]['H'], brute(seed[:24], 3, 10**7) == res['seed_base3'][1]['H']]

# (b), (c) controls in bases 3 and 5: ratio to sqrt(2 (q-2) q^n), the first-lattice-point scale
rnd = random.Random(20261203)
words = {'seed': seed, 'thue_morse': [bin(i).count('1') & 1 for i in range(96)]}
for k in range(8): words['random%d' % k] = [rnd.getrandbits(1) for _ in range(96)]
block = [rnd.getrandbits(1) for _ in range(40)]; pre = [rnd.getrandbits(1) for _ in range(5)]
words['periodic_5_40'] = (pre + block * 3)[:96]
res['ratios'] = {}
for q in (3, 5):
    for name, wd in words.items():
        res['ratios']['%s_base%d' % (name, q)] = [round(height(wd[:n], q)[0] / math.sqrt(2*(q-2)*q**n), 4) for n in LENS]
res['periodic_bound_base3'] = dict(H96=height(words['periodic_5_40'][:96], 3)[0], bound=3**5 * (3**40 - 2**40))

# (d) what the height excludes against the direct lag test, on the seed's 96 ticks
H96 = res['seed_base3'][-1]['H']
direct = set(); byheight = set(); pairs = 0
for T in range(0, 95):
    for P in range(1, 96 - T):
        pairs += 1
        if any(seed[t] != seed[t+P] for t in range(T, 96 - P)): direct.add((T, P))
        if 3**T * (3**P - 2**P) < H96: byheight.add((T, P))
res['exclusion'] = dict(pairs=pairs, by_direct_lag=len(direct), by_height=len(byheight),
                        height_not_direct=len(byheight - direct), largest_T_plus_P_by_height=max(T+P for T, P in byheight),
                        largest_T_plus_P_by_direct=max(T+P for T, P in direct))

# (e) which denominators q (coprime to 6) admit a surviving numerator cycle
def survives(q):
    mult = 3 * pow(2, -1, q) % q; seen = set()
    for a0 in range(1, q):
        if gcd(a0, q) != 1 or a0 in seen: continue
        orbit = []; a = a0
        while a not in seen: seen.add(a); orbit.append(a); a = a * mult % q
        if all(not (x % 2 == 1 and 3*x < q) and not (x % 2 == 0 and 3*x > 2*q) for x in orbit): return True
    return False
qs = [q for q in range(5, 2001) if gcd(q, 6) == 1]
dead = [q for q in qs if not survives(q)]
res['denominators'] = dict(tested=len(qs), no_surviving_cycle=len(dead), powers_of_7_dead=[q in dead for q in (7, 49, 343)],
                           first_dead=dead[:15], first_surviving=[q for q in qs if q not in dead][:15])
print(json.dumps(res, indent=1))
