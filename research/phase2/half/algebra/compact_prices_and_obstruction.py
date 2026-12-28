"""
Pull E13.1 — Exact periodic-orbit Pareto bounds for 0^4..0^10 and exact 2-row/multi-row
primal invariant-measure LP sweep for unrestricted 0^5..0^9 prices + minimal obstruction extraction.
"""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from fractions import Fraction


def r30(a, b, c):
    return a ^ (b | c)


def step_ring(row):
    n = len(row)
    return tuple(r30(row[(i - 1) % n], row[i], row[(i + 1) % n]) for i in range(n))


def orbit_stats(init_row):
    seen = {}
    seq = []
    cur = tuple(init_row)
    while cur not in seen:
        seen[cur] = len(seq)
        seq.append(cur)
        cur = step_ring(cur)
    cyc = seq[seen[cur]:]
    n = len(cur)
    P = len(cyc)
    area = n * P
    B = sum(sum(r) for r in cyc)
    Z0 = {}
    for L in range(1, 12):
        cnt = 0
        for r in cyc:
            for i in range(n):
                if all(r[(i + j) % n] == 0 for j in range(L)):
                    cnt += 1
        Z0[L] = cnt
    max_w = 0
    for r in cyc:
        if sum(r) == 0:
            max_w = 999
        else:
            dbl = r + r
            run = 0
            for b in dbl:
                if b == 0:
                    run += 1
                    if run > max_w:
                        max_w = run
                else:
                    run = 0
    return area, B, Z0, max_w, P


def bits_of(val, n):
    return tuple((val >> i) & 1 for i in range(n))


def run_part_b():
    print("=== PART B1: PERIODIC-ORBIT PARETO LOWER BOUNDS FOR 0^4..0^10 ===")
    orbits = []
    seen_stats = set()
    for n in range(2, 13):
        for mask in range(1, 1 << n):
            row = tuple((mask >> (n - 1 - i)) & 1 for i in range(n))
            if any(row[s:] + row[:s] < row for s in range(1, n)):
                continue
            area, B, Z0, max_w, P = orbit_stats(row)
            key = (Fraction(B, area), tuple(Fraction(Z0[L], area) for L in range(3, 11)), max_w)
            if key not in seen_stats:
                seen_stats.add(key)
                orbits.append((f"n={n},P={P}", area, B, Z0, max_w))

    extra = {
        "wave25": bits_of(0b0110111110001010010000011, 25),
        "wave38": bits_of(0x292608a009, 38),
        "ring23": bits_of(0x001351, 23),
    }
    for name, row in extra.items():
        area, B, Z0, max_w, P = orbit_stats(row)
        orbits.append((f"{name}(P={P})", area, B, Z0, max_w))
        print(f"  {name}: P={P}, B/A={Fraction(B,area)} ({B/area:.5f}), max_w={max_w}, Z0[5..10]={[Z0[L] for L in range(5,11)]}")

    print("\n  Exact periodic-orbit floor (no 0^L) and REQUIRED minimum price C in P*KN <= Q*B + C*Z(0^L):")
    for L in range(4, 11):
        noL = [o for o in orbits if o[4] < L]
        min_dens = min(Fraction(o[2], o[1]) for o in noL)
        attainers = [o[0] for o in noL if Fraction(o[2], o[1]) == min_dens]
        P_fl, Q_fl = min_dens.numerator, min_dens.denominator
        req_C = Fraction(P_fl, 1)
        worst = "all-0"
        for name, area, B, Z0, max_w in orbits:
            z = Z0[L]
            if z > 0:
                val = Fraction(P_fl * area - Q_fl * B, z)
                if val > req_C:
                    req_C = val
                    worst = f"{name} (B/A={Fraction(B,area)}, Z/A={Fraction(z,area)})"
        print(f"  L=0^{L:2d}: floor={P_fl}/{Q_fl} ({float(min_dens):.5f}, {attainers[:2]}) -> req C >= {req_C} ({float(req_C):.3f}) [{worst}]")

    print("\n=== PART B2: EXACT PRIMAL SHIFT-&-TIME-INVARIANT MEASURE LP SWEEP ===")
    def solve_primal_measure(w_raw, L, P_fl, Q_fl, C_price):
        N = 1 << w_raw
        M_sp = 1 << (w_raw - 1)
        M_tm = 1 << (w_raw - 2)
        mask_sp = M_sp - 1
        mask_tm = M_tm - 1
        nrows = 1 + (M_sp - 1) + (M_tm - 1)
        A_eq = lil_matrix((nrows, N), dtype=np.float64)
        b_eq = np.zeros(nrows, dtype=np.float64)
        b_eq[0] = 1.0
        c = np.zeros(N, dtype=np.float64)
        zero_mask_L = (1 << L) - 1
        shift_L = w_raw - L
        for u in range(N):
            A_eq[0, u] = 1.0
            b0 = (u >> (w_raw - 1)) & 1
            zL = 1 if ((u >> shift_L) & zero_mask_L) == 0 else 0
            c[u] = Q_fl * b0 + C_price * zL
            right = u & mask_sp
            left = u >> 1
            if right < M_sp - 1:
                A_eq[1 + right, u] += 1.0
            if left < M_sp - 1:
                A_eq[1 + left, u] -= 1.0
            mid = (u >> 1) & mask_tm
            child = ((u >> 2) ^ ((u >> 1) | u)) & mask_tm
            if child < M_tm - 1:
                A_eq[M_sp + child, u] += 1.0
            if mid < M_tm - 1:
                A_eq[M_sp + mid, u] -= 1.0
        return linprog(c, A_eq=A_eq.tocsr(), b_eq=b_eq, bounds=(0, None), method="highs")

    tests = [
        ("0^5 @ 1/2, C=1",     5,  1,  2,  1, range(6, 10)),
        ("0^5 @ 1/2, C=2",     5,  1,  2,  2, range(6, 10)),
        ("0^6 @ 12/25, C=11",  6, 12, 25, 11, range(8, 14)),
        ("0^6 @ 12/25, C=12",  6, 12, 25, 12, range(8, 14)),
        ("0^6 @ 12/25, C=15",  6, 12, 25, 15, range(8, 14)),
        ("0^6 @ 12/25, C=16",  6, 12, 25, 16, range(8, 14)),
        ("0^7 @ 13/28, C=12",  7, 13, 28, 12, range(9, 14)),
        ("0^7 @ 13/28, C=15",  7, 13, 28, 15, range(9, 14)),
        ("0^7 @ 13/28, C=18",  7, 13, 28, 18, range(9, 14)),
        ("0^8 @ 13/28, C=24",  8, 13, 28, 24, range(10, 14)),
        ("0^8 @ 13/28, C=36",  8, 13, 28, 36, range(10, 14)),
        ("0^9 @ 13/28, C=36",  9, 13, 28, 36, range(10, 14)),
    ]
    for label, L, P_fl, Q_fl, C_p, wrange in tests:
        vals = []
        last_res = None
        last_w = None
        for w in wrange:
            res = solve_primal_measure(w, L, P_fl, Q_fl, C_p)
            val = res.fun - P_fl
            vals.append(f"w={w}:{val:+.4f}")
            last_res = res
            last_w = w
            if val >= -1e-7:
                break
        print(f"  {label:18s}: " + "  ".join(vals))
        if label in ("0^6 @ 12/25, C=11", "0^9 @ 13/28, C=36") and last_res.fun - P_fl < -1e-6:
            supp = [(u, last_res.x[u]) for u in range(len(last_res.x)) if last_res.x[u] > 1e-6]
            B_avg = sum(p * ((u >> (last_w - 1)) & 1) for u, p in supp)
            Z_avg = sum(p * (1 if (u >> (last_w - L)) == 0 else 0) for u, p in supp)
            print(f"    -> Obstruction at w={last_w}: support={len(supp)}, E[B]={B_avg:.6f}, E[Z(0^{L})]={Z_avg:.6f}, Q*B+C*Z-P={last_res.fun-P_fl:+.6f}")
            supp.sort(key=lambda t: -t[1])
            for u, p in supp[:8]:
                s = format(u, f"0{last_w}b")
                ch = format(((u >> 2) ^ ((u >> 1) | u)) & ((1 << (last_w - 2)) - 1), f"0{last_w-2}b")
                print(f"       p={p:.5f}  {s} -> _{ch}_")


if __name__ == "__main__":
    run_part_b()
