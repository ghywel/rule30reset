"""The drift law against directly summed prefix charges on the single seed, for every cut J <= 400,
and against the pair (J+1, J+2) that the original lead used. Bit j of a row integer is wheel j."""
T, M = 6000, 420
mask = (1 << (M+3)) - 1; rows = []; r = 1
for t in range(T): rows.append(r); r = ((r << 2) ^ ((r << 1) | r)) & mask
s = lambda t, j: 1 if j >= 0 and rows[t] >> j & 1 else -1
def d(t, j):  # +1 at 100, -1 at 000, middle cell on wheel j
    l, c, q = s(t, j-1) > 0, s(t, j) > 0, s(t, j+1) > 0
    return 0 if c or q else (1 if l else -1)
P, S = 16, 1500                      # period 16 covers wheels to 420; S is past their settling
assert all(s(t, j) == s(t+P, j) for t in range(S, T-P) for j in range(M+1))
alt = [sum((-1)**t * s(t, j) for t in range(S, S+P)) for j in range(M+1)]
def prefix(J, t):                    # signed charge of wheels 0..J on the ray from the centre at t
    lo = max(0, (t-J)//2)
    return sum((-1)**m * d(t-1-m, t-1-2*m) for m in range(lo, t//2+1) if t-1-m >= 0)
good = lead = 0
for J in range(0, 401):
    a = 2*S + J                      # the start prefix_drift asks for in the centre column
    got = sum(prefix(J, t) for t in range(a, a+2*P))
    good += 2*got == (-1)**J * (alt[J] - alt[J+1])
    lead += abs(2*got) in (abs(alt[J+1]+alt[J+2]), abs(alt[J+1]-alt[J+2]))
print(f"drift law, pair (J, J+1): {good} of 401 cuts agree exactly")
print(f"pair (J+1, J+2), either relative sign: {lead} of 401")
bal = [J for J in range(401) if alt[J] == alt[J+1]]
print("cuts with no drift, J <= 100:", [J for J in bal if J <= 100], f"; {len(bal)} of 401 in all")
from fractions import Fraction
print('rest per tick by cut:', ', '.join(f'{J}: {Fraction((-1)**J*(alt[J]-alt[J+1]), 2*P)}' for J in range(32)))
for j in (6,7,8,9,10,27,28,29,30,31): print('wheel', j, 'from tick 1600:', ''.join('1' if s(t,j)>0 else '0' for t in range(1600,1616)), 'black', sum(s(t,j)>0 for t in range(1600,1616)), 'of 16')
# founder claim in part 3.3: 1, 101, 10101, ... share the white-minus-black excess of every row
def excess(x, w, n):
    out = []
    for _ in range(n):
        out.append(w - 2*bin(x).count('1')); x = (x << 2) ^ ((x << 1) | x); w += 2
    return out
base = excess(1, 1, 1500)
print("same row excess as the single cell, 1500 ticks:",
      all(excess(sum(4**k for k in range(q+1)), 2*q+1, 1500) == base for q in range(1, 9)))
