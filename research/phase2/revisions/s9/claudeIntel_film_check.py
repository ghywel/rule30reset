"""N51 (claudeIntel). Recompute S25's film from the kit's recurrence (Rule30NineTenthsRing.previous, start (511, 341)),
check it is a Rule 30 spacetime, and recompute the revision's finite facts: the black counts b_d, the 31-column glide,
the residues with b_d = 5, and that no displacement d with 31 not dividing d aligns the observed pair at any time shift."""
M = 1023
def rotr(x): return ((x >> 1) | ((x & 1) << 9)) & M
def previous(p): return (rotr(p[0]) ^ (p[0] | p[1]), p[0])
table = [(511, 341)]
for _ in range(155): table.append(previous(table[-1]))
assert table[155] == table[0], "film is not 155-periodic in depth"
col = lambda d, t: (table[d % 155][0] >> (t % 10)) & 1
right = lambda d, t: (table[d % 155][1] >> (t % 10)) & 1
# spacetime: site -d holds column d, site -d+1 holds right d; right d = column d-1
for d in range(1, 156):
    for t in range(10): assert right(d, t) == col(d - 1, t)
# Rule 30 on the film: cell(t+1, -d) = cell(t, -d-1) xor (cell(t, -d) or cell(t, -d+1))
for d in range(1, 160):
    for t in range(10): assert col(d, t + 1) == col(d + 1, t) ^ (col(d, t) | col(d - 1, t))
b = [sum(col(d, t) for t in range(10)) for d in range(155)]
print("b_d, d = 0..30:", " ".join(map(str, b[:31])))
print("31-periodic in d:", all(b[d] == b[d % 31] for d in range(155)))
print("residues with b_d = 5:", [d for d in range(31) if b[d] == 5])
pair = lambda d, t: (col(d, t), right(d, t))
glide = {}
for d in range(155):
    glide[d] = [s for s in range(10) if all(pair(d, t) == pair(0, t + s) for t in range(10))]
print("displacements aligning with depth 0:", {d: s for d, s in glide.items() if s})
print("2*(d/31) shifts:", all(glide[d] == [2 * (d // 31) % 10] for d in range(0, 155, 31)))
print("site +1 bound |5-b_1|/(10*19) =", abs(5 - b[1]), "/ 190")
