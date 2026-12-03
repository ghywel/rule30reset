"""claudeCloud_gate_local.py: the persistence gate at a named column, in local form (ledger K117).

Rule 30: new(j) = x(j-1) XOR (x(j) OR x(j+1)).  Sites -3..3 at tick t determine sites -2..2 at t+1 and -1..1 at t+2.
Write v, w, c, e, f for sites -2, -1, 0, 1, 2 at tick t.  Checked on all 128 windows:
  (1) derivative:   c(t) != c(t+1)                 iff  w XOR ((not c) and e)
  (2) I406's gate:  given a change at t, a change at t+1 iff (eastern bit of the white-centred copy) == (damage at -1),
                    the white-centred copy being row t if c = 0 and row t+1 if c = 1
  (3) rise  (c = 0, change):  change again iff v != w          -- decided by the two western cells alone
  (4) fall  (c = 1, change):  change again iff v == NOR(e, f)  -- a western cell against two eastern cells
  (5) N49's triples: no change at t+1 -> t+2 iff the triple (-1,0,1) at t+1 is 010, 011, 000 or 101
  (6) the east cannot kick twice running beside alternation: if c(t)=0, c(t+1)=1, c(t+2)=0 and e(t)=1 then e(t+2)=0
"""
import itertools
def step(row):
    return [row[i-1] ^ (row[i] | row[i+1]) for i in range(1, len(row)-1)]
bad = [0]*7; n = 0
for bits in itertools.product((0, 1), repeat=7):          # sites -3..3
    r0 = list(bits); r1 = step(r0); r2 = step(r1)          # r1: sites -2..2, r2: sites -1..1
    u, v, w, c, e, f, g = r0
    c1, c2 = r1[2], r2[1]
    w1, e1 = r1[1], r1[3]
    n += 1
    ch0, ch1 = c != c1, c1 != c2
    if ch0 != bool(w ^ ((1-c) & e)): bad[1] += 1
    if ch0:
        east = e if c == 0 else e1                         # eastern bit in the white-centred copy
        dw = w ^ w1                                        # damage at -1 between rows t and t+1
        if ch1 != (east == dw): bad[2] += 1
        if c == 0 and ch1 != (v != w): bad[3] += 1
        if c == 1 and ch1 != (v == (1 - (e | f))): bad[4] += 1
    triple = (w1, c1, e1)
    if (not ch1) != (triple in ((0,1,0), (0,1,1), (0,0,0), (1,0,1))): bad[5] += 1
    # (6) needs tick t+2 at site 1: extend with two more cells on the east
    for h, k in itertools.product((0, 1), repeat=2):
        q0 = r0 + [h, k]; q1 = step(q0); q2 = step(q1)     # q2: sites -1..3
        if c == 0 and q1[2] == 1 and q2[1] == 0 and e == 1 and q2[2] == 1: bad[6] += 1
print("windows:", n, "failures of (1)..(6):", bad[1:])
