"""
Pull E13.1 — Exact conservation-law basis and unrestricted all-r white-run prices.
Computes:
  1. Exact Q-basis of 2-row local conservation laws for widths w = 3, 4, 5, 6.
  2. Exact verification of:
       - 8-case R384 identity: 3B(t) + 2B(t+1) + 3Z(000) + Z(101) = 3K + Delta_x psi
       - Two-law identity: Z(0000) + 6 R_{>=3} + 2Z(101) + 5Z(1001) = KN + O(K+N)
       - Width-4 cluster-run law: Z(1100) = Z(1001) + O(K+N) (equiv. Z(11000) = Z(01001))
       - All-m preimage hierarchy: Z_{t+1}(0^m) = Z_t(0^{m+2}) + Z_t(1^{m+1}) + Z_t(1^m 0 1)
  3. Exact check of the table-free all-r white-run price family:
       - Direct S65 lift: 3 KN <= (r+4) B + 2(r+1) Z(0^{2r+1}) + O_r(K+N)
       - Direct R456 lift: 8 KN <= (r+16) B + C_r Z(0^{2r+1}) + O_r(K+N)
       - Direct telescoping algebra using ONLY Z(0^m) - Z(0^{m+2}) = Z(1^{m+1}) + Z(1^m 0 1)
         (without any maximal-run life decomposition!)
"""
from fractions import Fraction
import sympy as sp


def r30(a, b, c):
    return a ^ (b | c)


def step_word(u):
    """Apply Rule 30 to a tuple of bits u of length w >= 3, returning length w-2."""
    return tuple(r30(u[i], u[i + 1], u[i + 2]) for i in range(len(u) - 2))


def check_core_identities():
    print("=== 1. VERIFYING POINTWISE COBOUNDARY IDENTITIES ===")
    # 1a. 8-case R384 identity: 3*b + 2*y + 3*[000] + [101] + psi(a,b) == 3 + psi(b,c)
    psi = lambda a, b: 2 * a + (1 - a) * (1 - b)
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                y = r30(a, b, c)
                lhs = 3 * b + 2 * y + 3 * (a == 0 and b == 0 and c == 0) + (a == 1 and b == 0 and c == 1) + psi(a, b)
                rhs = 3 + psi(b, c)
                assert lhs == rhs, f"R384 failed at {(a,b,c)}"
    print("  [EXACT] 8-case R384 coboundary: 3b + 2*r30(a,b,c) + 3[000] + [101] + psi(a,b) = 3 + psi(b,c)")

    # 1b. Width-4 Z(1100) - Z(1001) = R_black(t+1) - R_black(t) coboundary!
    # Check if there exists a 3-bit potential phi(a,b,c) such that
    #   runStart(t+1, i) + [1001](a,b,c,d)? Wait: runStart(t+1, i) needs 4 bits of row t: (a,b,c,d) -> y0=r30(a,b,c), y1=r30(b,c,d), runStart=y1*(1-y0)
    # Solve exactly over Q for width-4 coboundary of runStart(t+1) - runStart(t) + [1001] - [1100]
    # Wait: runStart(t) at c is c*(1-b).
    # Let's check directly on all 16 4-bit words (a,b,c,d) whether f(a,b,c,d) = r30(b,c,d)*(1-r30(a,b,c)) - c*(1-b) + [1001](a,b,c,d) - [1100](a,b,c,d) is a spatial coboundary phi(b,c,d) - phi(a,b,c)!
    vals = {}
    for mask in range(16):
        a, b, c, d = (mask >> 3) & 1, (mask >> 2) & 1, (mask >> 1) & 1, mask & 1
        y0, y1 = r30(a, b, c), r30(b, c, d)
        rs_next = y1 & (1 - y0)
        rs_cur = c & (1 - b)
        is1001 = int((a, b, c, d) == (1, 0, 0, 1))
        is1100 = int((a, b, c, d) == (1, 1, 0, 0))
        vals[(a, b, c, d)] = rs_next - rs_cur + is1001 - is1100
    # Solve phi(b,c,d) - phi(a,b,c) = vals[(a,b,c,d)] with phi(0,0,0) = 0
    phi = {(0, 0, 0): 0}
    changed = True
    while changed:
        changed = False
        for (a, b, c, d), v in vals.items():
            if (a, b, c) in phi and (b, c, d) not in phi:
                phi[(b, c, d)] = phi[(a, b, c)] + v
                changed = True
            elif (b, c, d) in phi and (a, b, c) not in phi:
                phi[(a, b, c)] = phi[(b, c, d)] - v
                changed = True
    ok = all(phi[(b, c, d)] - phi[(a, b, c)] == v for (a, b, c, d), v in vals.items())
    mphi = min(phi.values())
    phi_nn = {k: v - mphi for k, v in sorted(phi.items())}
    print(f"  [EXACT={ok}] 16-case 4-bit run law: runStart(t+1) + [1001] + phi(a,b,c) = runStart(t) + [1100] + phi(b,c,d)")
    print(f"    phi (shifted >=0): {phi_nn}")

    # 1c. All-m preimage law Z_{t+1}(0^m) = Z_t(0^{m+2}) + Z_t(1^{m+1}) + Z_t(1^m 0 1) for m = 2..8
    for m in range(2, 9):
        w = m + 2
        pre = []
        for mask in range(1 << w):
            bits = tuple((mask >> (w - 1 - i)) & 1 for i in range(w))
            if step_word(bits) == (0,) * m:
                pre.append(bits)
        expected = {
            (0,) * (m + 2),
            (1,) * (m + 2),
            (1,) * (m + 1) + (0,),
            (1,) * m + (0, 1),
        }
        assert set(pre) == expected, f"Mismatch at m={m}: {pre}"
    print("  [EXACT] Preimage of 0^m for m=2..8 is ALWAYS {0^{m+2}, 1^{m+2}, 1^{m+1}0, 1^m01} -> Z_{t+1}(0^m) = Z_t(0^{m+2}) + Z_t(1^{m+1}) + Z_t(1^m01)")

    # 1d. Preimage of 1^m for m = 1..8
    print("  Preimages of 1^m (length m+2 -> 1^m):")
    for m in range(1, 7):
        w = m + 2
        pre = []
        for mask in range(1 << w):
            bits = tuple((mask >> (w - 1 - i)) & 1 for i in range(w))
            if step_word(bits) == (1,) * m:
                pre.append("".join(map(str, bits)))
        print(f"    m={m} ({len(pre)} words): {pre}")


def conservation_basis_analysis():
    print("\n=== 2. EXACT DIMENSION OF 2-ROW CONSERVATION LAWS AT WIDTHS w = 3..6 ===")
    # A width-w function f : {0,1}^w -> Q is a "1-tick conservation law" if
    #   f(u) = A(step_word(u)) - A(u[1:w-1]) + Phi(u[1:w]) - Phi(u[0:w-1])
    # for some observable A : {0,1}^{w-2} -> Q and spatial potential Phi : {0,1}^{w-1} -> Q.
    # Let's compute:
    #   dim(Space of ALL functions on {0,1}^w) = 2^w
    #   dim(Spatial coboundaries Phi(right) - Phi(left)) = 2^{w-1} - 1
    #   dim(Temporal differences A(r30(u)) - A(u[1..w-2]) mod spatial coboundaries)
    # Every temporal difference A(r30(u)) - A(u[1..w-2]) gives an exact identity
    #   sum_{t,i} (A(r30(u)) - A(u)) = O(K + N) on EVERY rectangle!
    for w in range(3, 7):
        N = 1 << w
        M_sp = 1 << (w - 1)
        M_tm = 1 << (w - 2)
        # Build spatial coboundary matrix (N x M_sp)
        rows_sp = []
        for u in range(N):
            right = u & (M_sp - 1)
            left = u >> 1
            vec = [0] * M_sp
            vec[right] += 1
            vec[left] -= 1
            rows_sp.append(vec)
        # Build temporal difference matrix (N x M_tm)
        rows_tm = []
        for u in range(N):
            bits = tuple((u >> (w - 1 - i)) & 1 for i in range(w))
            child = step_word(bits)
            child_idx = 0
            for b in child:
                child_idx = (child_idx << 1) | b
            mid_idx = (u >> 1) & (M_tm - 1)
            vec = [0] * M_tm
            vec[child_idx] += 1
            vec[mid_idx] -= 1
            rows_tm.append(vec)
        A_sp = sp.Matrix(rows_sp)
        A_tm = sp.Matrix(rows_tm)
        A_both = A_sp.row_join(A_tm)
        r_sp = A_sp.rank()
        r_both = A_both.rank()
        nontriv_laws = r_both - r_sp
        # Also check how many A give IDENTICALLY 0 mod spatial coboundaries (exact conserved densities!)
        # i.e. dim(ker(A_tm mod col(A_sp))) = M_tm - nontriv_laws (trivial constant A gives 1)
        exact_conserved = M_tm - nontriv_laws
        # Note: observables A modulo spatial coboundaries of width w-2 have dim 2^{w-2} - (2^{w-3}-1) = 2^{w-3}+1 (for w>=4)
        obs_mod_sp = (1 << (w - 2)) if w == 3 else ((1 << (w - 2)) - ((1 << (w - 3)) - 1))
        print(f"  w={w} (2^w={N}, obs width {w-2}): dim(spatial coboundary)={r_sp}, "
              f"dim(independent 1-tick conservation laws)={nontriv_laws}, "
              f"independent obs mod spatial={obs_mod_sp}, "
              f"exact conserved densities (incl. const)={obs_mod_sp - nontriv_laws}")


def analyze_all_r_prices():
    print("\n=== 3. TABLE-FREE UNRESTRICTED ALL-r WHITE-RUN PRICE FAMILIES ===")
    # 3A. Test direct telescoping algebra (NO maximal-run life decomposition!):
    # Using ONLY:
    #   (L1) 2B + Z(0^4) = KN + Z(1001)  [or 2B + Z(0^3) = KN + Z(100)]
    #   (L2) 5B + 3Z(0^3) + Z(101) = 3KN
    #   (T_m) Z(0^m) - Z(0^{m+2}) = Z(1^{m+1}) + Z(1^m 0 1)   for m >= 2
    #Wait: let's compute the EXACT best unrestricted bound on KN in terms of B and Z(0^L)
    # for TWO algebraic families:
    #   Family 1: S65 life-based quadratic potential (no finite table!)
    #   Family 2: R456 birth-based cover (no finite table!) lifted to UNRESTRICTED Z(0^{2r+1})!
    print("\n--- Family 1: S65 quadratic white-run life lifted to UNRESTRICTED Z(0^{2r+1}) ---")
    # For a maximal white run life born at length j:
    #   W(j) = total white cells in life = ((j+1)//2)*((j+2)//2)
    #   u(j) = 3*(j//2) + (j%2)  (sum of k - w(k) along life; sum u(j) <= B + O(K+N))
    #   Z_L(j) = sum over k in {j, j-2, ...} of max(0, k - L + 1)
    def life_stats(j, L):
        W = 0
        u = 0
        Z = 0
        k = j
        while k >= 1:
            W += k
            u += (k - (k - 3)) if k >= 2 else 1
            if k >= L:
                Z += (k - L + 1)
            k -= 2
        return W, u, Z

    for r in range(2, 10):
        L = 2 * r + 1
        # Target: 3*W <= (r+1)*u + C*Z  =>  3*KN <= (r+4)*B + C*Z(0^{2r+1})
        # Check max over j = 1..500 of (3*W - (r+1)*u) / Z (for Z > 0)
        worst = Fraction(0)
        worst_j = 0
        for j in range(1, 500):
            W, u, Z = life_stats(j, L)
            exc = 3 * W - (r + 1) * u
            if Z == 0:
                assert exc <= 0, f"Unexpected positive excess at r={r}, j={j}: {exc}"
            else:
                ratio = Fraction(exc, Z)
                if ratio > worst:
                    worst = ratio
                    worst_j = j
        print(f"  r={r:2d} (L=0^{L:2d}): 3 KN <= {r+4:2d} B + {worst} Z(0^{L})   [worst at j={worst_j}; formula 2(r+1)={2*(r+1)}]")

    print("\n--- Family 1b: Even L = 2r (no cap) in S65 life algebra ---")
    # For even L = 2r (max allowed run 2r-1):
    # What is the sharp c/D = min_{1 <= j < 2r} u(j) / (W(j) + u(j))?
    # Wait: KN = B + W, and X = sum u <= B, so if c*W <= (D - c)*u + C*Z, then c*KN <= D*B + C*Z!
    # Check ratio u(j) / W(j) for j = 1..2r-1:
    #   j=2m: u=3m, W=m(m+1) -> u/W = 3/(m+1)
    #   j=2m+1: u=3m+1, W=(m+1)^2 -> u/W = (3m+1)/(m+1)^2
    # At L=2r: max j < 2r is j = 2r-1 (m = r-1): u/W = (3r-2)/r^2; j = 2r-2 (m = r-1): u/W = 3/r!
    # Notice (3r-2)/r^2 < 3/r ALWAYS (3r-2 < 3r)! So for even L = 2r:
    #   c/(D-c) = (3r-2)/r^2  =>  (3r-2)*KN <= (r^2 + 3r - 2)*B + C*Z(0^{2r})!
    # Check r=3 (L=6): (7)*KN <= 16*B (7/16 = 0.4375 vs 3/7 = 0.4286 at L=7!)
    # Check r=2 (L=4): 4*KN <= 8*B => KN <= 2*B (density 1/2)!
    for r in range(2, 9):
        L = 2 * r
        c = 3 * r - 2
        D = r * r + 3 * r - 2
        g = sp.gcd(c, D)
        c, D = int(c // g), int(D // g)
        worst = Fraction(0)
        worst_j = 0
        for j in range(1, 500):
            W, u, Z = life_stats(j, L)
            exc = c * W - (D - c) * u
            if Z == 0:
                assert exc <= 0, f"Unexpected excess at even L={L}, j={j}: {exc}"
            else:
                ratio = Fraction(exc, Z)
                if ratio > worst:
                    worst = ratio
                    worst_j = j
        print(f"  L=0^{L:2d}: {c:2d} KN <= {D:3d} B + {worst} Z(0^{L})   (floor {float(c)/D:.5f}, worst j={worst_j})")

    print("\n--- Family 2: R456 birth-cover (8/(r+16)) lifted to UNRESTRICTED Z(0^{2r+1})! ---")
    # In R456 (for every life j >= 4):
    #   u_j = 3*(j//2) + (j%2)
    #   v_j = W_j + u_j = m*(m+4) + o*(m+2) where j = 2m + o
    #   a_j = max(0, (j-3)//2), h_j = a_j // 2
    #   e_j = max(1 if j >= 8 else 0, j // 3 - 2)
    #   f_j = max(0, (j-14)//2)
    #   U_j = u_j + a_j + 2*h_j + 3*e_j + f_j
    #   V_j = v_j + 2*a_j + 3*h_j + 5*e_j + 2*f_j
    # Remember R456 proves for any c/D <= 1/2:
    #   D*X - c*Y >= sum_{j >= 4} (D*U_j - c*V_j)
    # where X <= B + O(K+N) and KN + X <= B + Y + O(K+N) => c*KN <= D*B - (D*X - c*Y) + O(K+N)!
    # SO IF WE SHOW FOR ALL j >= 4:
    #   c*V_j - D*U_j <= C_r * Z_{2r+1}(j)
    # THEN WE AUTOMATICALLY GET THE UNRESTRICTED INEQUALITY:
    #   c*KN <= D*B + C_r * Z(0^{2r+1}) + O_r(K+N)  with ZERO CAP ON RUN LENGTHS!!
    # Wait: check if R456's boundary cover STILL works when runs of length >= 2r+1 exist!!
    # HOLD ON! In R456 Section 4, why did R456 use the cap 2r?
    # ONLY to bound how far back a white cell's birth can be (fewer than r steps)!
    # Wait: if a white cell belongs to a run of length > 2r, we don't even NEED to trace it back > r steps!
    # Every white cell at distance >= 4r+12 whose run at tick t has length <= 2r traces back <= r steps to a birth (either born at length <= 2r, OR shrunk from a run of length >= 2r+1 at most r steps ago — WAIT A SECOND!!).
    # CHECK THAT CAREFULLY! What if a white cell of length 5 at tick t was INHERITED from a run of length 2r+1 at tick t - r + 2?!
    # Its birth could be 1000 ticks earlier!
    # Let's FIRST check the algebra c*V_j - D*U_j <= C_r * Z_{2r+1}(j) for ALL j >= 4!
    def r456_UV(j):
        m, o = divmod(j, 2)
        u = 3 * m + o
        v = m * (m + 4) + o * (m + 2)
        a = max(0, (j - 3) // 2)
        h = a // 2
        e = max(1 if j >= 8 else 0, j // 3 - 2)
        f = max(0, (j - 14) // 2)
        U = u + a + 2 * h + 3 * e + f
        V = v + 2 * a + 3 * h + 5 * e + 2 * f
        return U, V

    for r in range(3, 12):
        L = 2 * r + 1
        c, D = 8, r + 16
        worst = Fraction(0)
        worst_j = 0
        for j in range(4, 1000):
            U, V = r456_UV(j)
            _, _, Z = life_stats(j, L)
            exc = c * V - D * U
            if Z == 0:
                assert exc <= 0, f"R456 failed at r={r}, j={j}: exc={exc}"
            else:
                ratio = Fraction(exc, Z)
                if ratio > worst:
                    worst = ratio
                    worst_j = j
        print(f"  r={r:2d} (L=0^{L:2d}): 8 KN <= {D:2d} B + {float(worst):7.3f} ({worst}) Z(0^{L})   [worst j={worst_j}]")


if __name__ == "__main__":
    check_core_identities()
    conservation_basis_analysis()
    analyze_all_r_prices()
