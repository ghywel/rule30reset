# claudeCloud, K119: local identities used in the east-side note, each checked on every window.
# Rule 30: new(j) = x(j-1) XOR (x(j) OR x(j+1)).  Sites: w = -1, c = 0, e = +1, f = +2, g = +3, h = +4.
import itertools
from fractions import Fraction

def step(row):                       # row: list of cells; returns the cells that are still determined
    return [row[i - 1] ^ (row[i] | row[i + 1]) for i in range(1, len(row) - 1)]

# (1) Beside an alternating centre: a kick (black at +1 on a white tick) happens exactly when +1, +2, +3 were all
#     white at the previous white tick.  Window: centre 0 at t, 1 at t+1, 0 at t+2; cells +1..+5 free at t.
bad = 0
for y in itertools.product((0, 1), repeat=5):
    r0 = [0] + list(y)               # sites 0..5 at the white tick t
    e1 = r0[0] ^ (r0[1] | r0[2]); f1 = r0[1] ^ (r0[2] | r0[3])
    e2 = 1 ^ (e1 | f1)               # the centre is black at t+1
    bad += (e2 == 1) != (y[0] == 0 and y[1] == 0 and y[2] == 0)
print("(1) kick at t+2  <=>  +1,+2,+3 white at t (centre white at t, black at t+1): failures", bad, "of 32")

# (2) Free centre.  Row t on sites -1..+4.  The pair at +1,+2 returns after two ticks.
tab = {}
for w, c, e, f, g, h in itertools.product((0, 1), repeat=6):
    c1 = w ^ (c | e); e1 = c ^ (e | f); f1 = e ^ (f | g); g1 = f ^ (g | h)
    e2 = c1 ^ (e1 | f1); f2 = e1 ^ (f1 | g1)
    ret = (e2, f2) == (e, f)
    key = (ret, c, c1)
    tab[key] = tab.get(key, 0) + 1
ret_change = sum(v for (r, c, c1), v in tab.items() if r and c != c1)
ret00 = tab.get((True, 0, 0), 0); ret11 = tab.get((True, 1, 1), 0)
print("(2) pair at +1,+2 equal at t and t+2 (I399): with a centre change", ret_change, "; with 00:", ret00, "; with 11:", ret11, "of 64")
print("    fair row: P(return) =", Fraction(ret00 + ret11, 64), " P(return and 00) =", Fraction(ret00, 64), " P(return and 11) =", Fraction(ret11, 64),
      "; P(00) = P(11) = 1/4, so the return certifies", Fraction(ret00, 16), "of white repeats and", Fraction(ret11, 16), "of black repeats")

# (3) Which side decides the next centre colour.  c(t+1) = w XOR (c OR e).
print("(3) centre black at t: c(t+1) = NOT w, whatever the east:", all((w ^ (1 | e)) == 1 - w for w in (0, 1) for e in (0, 1)))
print("    centre white at t: c(t+1) = w XOR e:", all((w ^ (0 | e)) == (w ^ e) for w in (0, 1) for e in (0, 1)))

# (4) The target of K118 in one word of the centre column.  At a fall (c(t)=1, c(t+1)=0) the centre is white again
#     at t+2 exactly when site -2 differs from NOR(+1,+2); and that is: sites -1 and +1 equal at the white tick t+1.
bad = 0
for v, w, c, e, f in itertools.product((0, 1), repeat=5):
    if not (c == 1 and (w ^ (c | e)) == 0): continue          # a fall
    w1 = v ^ (w | c); e1 = c ^ (e | f); c2 = w1 ^ (0 | e1)
    bad += (c2 == 0) != (v != (1 - (e | f)))
    bad += (c2 == 0) != (w1 == e1)
print("(4) fall then white again  <=>  v != NOR(e,f)  <=>  sites -1 and +1 equal at the white tick: failures", bad)

# (5) Fixed west, fair east is not a fair centre.  The seed's own west (all white) with a black centre:
#     the centre is black again at the next tick for every east.
print("(5) all-white west, black centre: next centre colour for e = 0, 1:", [(0 ^ (1 | e)) for e in (0, 1)])
