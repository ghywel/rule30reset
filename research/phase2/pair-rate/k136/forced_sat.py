"""Forced eastern bits of the fair two-column word, decided by SAT (claudeCloud, K136).

Observe columns -1 and 0 of a fair Rule 30 row through tick L.  Disclose the true
eastern seed bits e_1, e_2, ... from near to far.  Bit e_j is *forced* when the word
and e_1..e_{j-1} leave only one value for it.  The west is fixed by the two columns,
so e_j is forced exactly when no eastern seed e' with e'_i = e_i (i<j), e'_j != e_j
reproduces column 0 through tick L.  Column -1 then follows automatically.

Unknown cells y[t][p] for p >= 1, p + t <= L.  Constraints:
  x_{t+1}(0) = x_t(-1) XOR (x_t(0) OR y_t(1))          (t < L)
  y_{t+1}(p) = left XOR (y_t(p) OR y_t(p+1))           (p >= 1, p + t + 1 <= L)
with left = x_t(0) for p = 1.  One incremental solver per sampled row; for each j the
assumptions fix y_0(1..j).

usage: forced_sat.py L SAMPLES SEED [exact|sample|stream] [SOLVER]
  exact: enumerate every cone; stream: one line per sampled row (L, seed, index, forced count,
  forced flags by depth, seconds); default solver cd19.
exact/sample print one line: L, rows, mean forced, standard error, per-depth forced rates.
"""
import sys, random, itertools, time
from pysat.solvers import Solver

def word_and_east(L, bits):
    # bits: list of 2L+2 seeds for sites -L-1..L ; index i <-> site i-L-1
    row = bits[:]
    off = L + 1
    colm1 = [row[off - 1]]; col0 = [row[off]]
    lo, hi = 0, len(row) - 1
    for t in range(L):
        new = row[:]
        for i in range(lo + 1, hi):
            new[i] = row[i - 1] ^ (row[i] | row[i + 1])
        lo += 1; hi -= 1
        row = new
        colm1.append(row[off - 1]); col0.append(row[off])
    return colm1, col0, bits[off + 1:]

def build(L, colm1, col0):
    var = {}
    def v(t, p):
        k = (t, p)
        if k not in var:
            var[k] = len(var) + 1
        return var[k]
    for p in range(1, L + 1):
        v(0, p)
    cls = []
    def rel(a, b, d, c):
        # c = a XOR (b OR d); each argument is either a bool constant or a literal (int)
        for va, vb, vd, vc in itertools.product((0, 1), repeat=4):
            if vc == (va ^ (vb | vd)):
                continue
            clause = []; sat = False
            for x, val in ((a, va), (b, vb), (d, vd), (c, vc)):
                if isinstance(x, bool):
                    if x != bool(val):
                        sat = True; break
                else:
                    clause.append(-x if val else x)
            if sat:
                continue
            if not clause:
                return False
            cls.append(clause)
        return True
    ok = True
    for t in range(L):
        ok &= rel(bool(colm1[t]), bool(col0[t]), v(t, 1), bool(col0[t + 1]))
    for t in range(L):
        for p in range(1, L - t):
            left = bool(col0[t]) if p == 1 else v(t, p - 1)
            ok &= rel(left, v(t, p), v(t, p + 1), v(t + 1, p))
    assert ok
    return var, cls

def true_cells(L, bits):
    # values of the eastern triangle cells (t,p), p >= 1, p + t <= L, on the true row
    off = L + 1; row = bits[:]; vals = {}
    lo, hi = 0, len(row) - 1
    for t in range(L + 1):
        for p in range(1, L - t + 1):
            vals[(t, p)] = row[off + p]
        new = row[:]
        for i in range(lo + 1, hi):
            new[i] = row[i - 1] ^ (row[i] | row[i + 1])
        lo += 1; hi -= 1; row = new
    return vals

def forced_profile(L, bits, solver):
    colm1, col0, east = word_and_east(L, bits)
    var, cls = build(L, colm1, col0)
    out = []
    with Solver(name=solver, bootstrap_with=cls) as s:
        # start the search at the true row: a compensating perturbation is usually nearby
        s.set_phases([var[k] if v else -var[k] for k, v in true_cells(L, bits).items()])
        # sanity: the true east is a solution
        assert s.solve(assumptions=[var[(0, p)] if east[p - 1] else -var[(0, p)] for p in range(1, L + 1)])
        for j in range(1, L + 1):
            ass = [var[(0, p)] if east[p - 1] else -var[(0, p)] for p in range(1, j)]
            ass.append(-var[(0, j)] if east[j - 1] else var[(0, j)])
            out.append(0 if s.solve(assumptions=ass) else 1)
    return out

def main():
    L = int(sys.argv[1]); n = int(sys.argv[2]); seed = int(sys.argv[3])
    exact = len(sys.argv) > 4 and sys.argv[4] == 'exact'
    solver = sys.argv[5] if len(sys.argv) > 5 else 'cd19'
    tot = [0] * L; s1 = 0; s2 = 0; cnt = 0
    stream = len(sys.argv) > 4 and sys.argv[4] == 'stream'
    if exact:
        gen = (list(map(int, f'{u:0{2*L+2}b}')) for u in range(1 << (2 * L + 2)))
    else:
        rng = random.Random(seed)
        gen = ([rng.getrandbits(1) for _ in range(2 * L + 2)] for _ in range(n))
    for k, bits in enumerate(gen):
        start = time.time()
        prof = forced_profile(L, bits, solver)
        if stream:
            print(f"{L}\t{seed}\t{k}\t{sum(prof)}\t{''.join(map(str, prof))}\t{time.time() - start:.1f}", flush=True)
            continue
        f = sum(prof); s1 += f; s2 += f * f; cnt += 1
        for j, b in enumerate(prof):
            tot[j] += b
    if stream:
        return
    mean = s1 / cnt; var = s2 / cnt - mean * mean
    se = (var / max(cnt - 1, 1)) ** 0.5 if not exact else 0.0
    print(f"{L}\t{cnt}\t{mean:.6f}\t{se:.6f}\t" + ",".join(f"{x/cnt:.6f}" for x in tot), flush=True)

if __name__ == '__main__':
    main()
