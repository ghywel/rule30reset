"""Independent verifier for Rule30BulkUpperPrice.lean, diagonal-period bias, and left-bounded forks."""
from fractions import Fraction
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def step_row(r, a, z, w):
    return (((r << 1) | a) ^ (r | (r >> 1) | (z << (w - 1)))) & ((1 << w) - 1)


def edge_idx(w, r, s):
    return 4 * r + 2 * (s >> (w - 1)) + (s & 1)


def parse_array(src, name):
    m = re.search(rf"private def {name} : Array Nat := #\[(.*?)\]", src, re.S)
    assert m, f"missing array {name}"
    return [int(x) for x in re.findall(r"\d+", m.group(1))]


def parse_hex(src, name):
    m = re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", src)
    assert m, f"missing hex {name}"
    return int(m.group(1), 16)


def ring_patches(row_str, w):
    L = len(row_str)
    cur = [int(c) for c in row_str]
    rows, seen = [], {}
    while tuple(cur) not in seen:
        seen[tuple(cur)] = len(rows)
        rows.append(list(cur))
        cur = [cur[(i - 1) % L] ^ (cur[i] | cur[(i + 1) % L]) for i in range(L)]
    out = set()
    for t in range(len(rows)):
        rw, nw = rows[t], rows[(t + 1) % len(rows)]
        for i in range(L):
            r = sum(rw[(i + k) % L] << k for k in range(w))
            s = sum(nw[(i + k) % L] << k for k in range(w))
            out.add((r, s))
    return out


def verify_lean_tables():
    src = (HERE / "Rule30BulkUpperPrice.lean").read_text()

    def check_table(w, h_name, g_name, T, U, lhs_fn, rhs_fn, label):
        h = parse_array(src, h_name)
        g = parse_array(src, g_name)
        assert len(h) == (1 << w) and len(g) == (1 << (w + 1))
        assert max(h) <= T and max(g) <= U
        m1 = (1 << (w - 1)) - 1
        zeros = 0
        for r in range(1 << w):
            for a in (0, 1):
                for z in (0, 1):
                    s = step_row(r, a, z, w)
                    eL = edge_idx(w - 1, r & m1, s & m1)
                    eR = edge_idx(w - 1, r >> 1, s >> 1)
                    lhs = lhs_fn(r, s) + h[r] + g[eL]
                    rhs = rhs_fn(r, s) + h[s] + g[eR]
                    assert lhs <= rhs, f"{label} failed at r={r} a={a} z={z}"
                    if lhs == rhs:
                        zeros += 1
        print(f"OK {label:38s}: w={w} patches={4*(1<<w):4d} T={max(h):3d} U={max(g):3d} zero_slack={zeros}")

    m5_mask = parse_hex(src, "molina5Mask")
    both_mask = parse_hex(src, "bothUpperMask")
    g5_w5 = ring_patches("11100", 5)
    g5_w7 = ring_patches("11100", 7)
    g17_w7 = ring_patches("00011011001011101", 7)
    both_w7 = g5_w7 | g17_w7
    assert m5_mask == sum(1 << edge_idx(5, r, s) for r, s in g5_w5)
    assert both_mask == sum(1 << edge_idx(7, r, s) for r, s in both_w7)

    # Check overlap uniqueness and disjointness for molina5 (w=5) and molina5 U ring17 (w=7)
    l5 = {(r & 15, s & 15) for r, s in g5_w5}
    r5 = {(r >> 1, s >> 1) for r, s in g5_w5}
    assert len(l5) == 5 and len(r5) == 5 and l5 == r5
    l5_7 = {(r & 63, s & 63) for r, s in g5_w7}
    r5_7 = {(r >> 1, s >> 1) for r, s in g5_w7}
    l17_7 = {(r & 63, s & 63) for r, s in g17_w7}
    r17_7 = {(r >> 1, s >> 1) for r, s in g17_w7}
    assert l5_7.isdisjoint(l17_7) and r5_7.isdisjoint(r17_7)
    assert len(l5_7 | l17_7) == 22 and len(r5_7 | r17_7) == 22
    print("OK overlap uniqueness: molina5 (5 unique 4-bit), molina5 U ring17 (22 disjoint unique 6-bit)")

    check_table(3, "hThree", "gThree", 1, 1,
                lambda r, s: 2 * (r & 1),
                lambda r, s: 1 + (1 if (r & 7) == 7 else 0),
                "2B <= KN + Z_111")
    check_table(4, "h1001", "g1001", 1, 1,
                lambda r, s: 2 * (r & 1),
                lambda r, s: 1 + (1 if (r & 15) == 9 else 0),
                "2B <= KN + Z_1001")
    check_table(4, "hExactU", "gExactU", 1, 2,
                lambda r, s: 2 * (r & 1) + (1 if (r & 15) == 0 else 0),
                lambda r, s: 1 + (1 if (r & 15) == 9 else 0),
                "2B + Z_0000 <= KN + Z_1001")
    check_table(4, "hExactL", "gExactL", 1, 2,
                lambda r, s: 1 + (1 if (r & 15) == 9 else 0),
                lambda r, s: 2 * (r & 1) + (1 if (r & 15) == 0 else 0),
                "KN + Z_1001 <= 2B + Z_0000")
    check_table(5, "hMol5", "gMol5", 9, 11,
                lambda r, s: 15 * (r & 1) + (0 if (m5_mask >> edge_idx(5, r, s)) & 1 else 1),
                lambda r, s: 9,
                "15B + D_molina5 <= 9KN")
    check_table(5, "hZ11100", "gZ11100", 11, 10,
                lambda r, s: 17 * (r & 1),
                lambda r, s: 9 + (6 if (r & 31) == 7 else 0),
                "17B <= 9KN + 6 Z_11100")
    check_table(7, "hTwoWave", "gTwoWave", 395, 395,
                lambda r, s: 578 * (r & 1) + (0 if (both_mask >> edge_idx(7, r, s)) & 1 else 7),
                lambda r, s: 306 + (204 if (r & 31) == 7 else 0),
                "578B + 7 D_both <= 306KN + 204 Z_11100")


def verify_diag_scans_and_forks():
    def rotr(x, P):
        return ((x >> 1) | ((x & 1) << (P - 1))) & ((1 << P) - 1)

    for P in range(1, 9):
        mask = (1 << P) - 1
        N = 1 << (2 * P)
        vis = bytearray(N)
        lt = eq = gt = zc_nt = 0
        min_nz = Fraction(2, 1)
        max_d = Fraction(0, 1)
        for s in range(N):
            if vis[s]:
                continue
            cur, path = s, []
            while not vis[cur]:
                vis[cur] = 1
                path.append(cur)
                u, v = cur >> P, cur & mask
                cur = (((rotr(v, P) ^ (u | v)) & mask) << P) | u
            if vis[cur] == 1:
                cyc = path[path.index(cur) :]
                b = sum((st >> P).bit_count() for st in cyc)
                tot = len(cyc) * P
                fr = Fraction(b, tot)
                if 2 * b < tot:
                    lt += 1
                elif 2 * b == tot:
                    eq += 1
                else:
                    gt += 1
                if b > 0 and any((st >> P) == 0 for st in cyc):
                    zc_nt += 1
                if b > 0 and fr < min_nz:
                    min_nz = fr
                if fr > max_d:
                    max_d = fr
            for st in path:
                vis[st] = 2
        if P in (2, 4):
            assert min_nz == Fraction(1, 2) and max_d == Fraction(1, 2)
        if P == 3:
            assert min_nz == Fraction(19, 36) and max_d == Fraction(19, 36) and zc_nt == 1
        if P == 8:
            assert lt == 11 and eq == 5 and gt == 8 and zc_nt == 10
            assert min_nz == Fraction(123, 256) and max_d == Fraction(547, 1064)
        print(f"OK DIAG P={P}: lt={lt:2d} eq={eq:2d} gt={gt:2d} zcol_nz={zc_nt:2d} min_nz={min_nz} max={max_d}")

    # Exhaustive universal left-bounded fork tree through P <= 16
    def next_diag(u, v, P):
        mask = (1 << P) - 1
        if v != 0:
            t0 = (v & -v).bit_length() - 1
            w, cur = 0, ((u >> t0) & 1) ^ 1
            for step in range(P):
                t = (t0 + 1 + step) % P
                if cur:
                    w |= 1 << t
                cur = (((u >> t) & 1) ^ 1) if ((v >> t) & 1) else (((u >> t) & 1) ^ cur)
            return P, [w]
        if u.bit_count() % 2 == 0:
            w, cur = 0, 0
            for t in range(P):
                if cur:
                    w |= 1 << t
                cur ^= (u >> t) & 1
            return P, [w, w ^ mask]
        u2 = u | (u << P)
        w2, cur = 0, 0
        for t in range(2 * P):
            if cur:
                w2 |= 1 << t
            cur ^= (u2 >> t) & 1
        return 2 * P, [w2]

    exits = []
    first_fork = None

    def dfs(j, u, v, P, path, b, c):
        nonlocal first_fork
        while True:
            newP, opts = next_diag(u, v, P)
            if newP == 32:
                exits.append((path, j, b / c))
                return
            if len(opts) == 1:
                if newP != P:
                    v = v | (v << P)
                    P = newP
                w = opts[0]
                b += w.bit_count()
                c += P
                u, v = v, w
                j += 1
            else:
                if first_fork is None:
                    first_fork = (j, P)
                for bi, w in enumerate(opts):
                    dfs(j + 1, v, w, P, path + str(bi), b + w.bit_count(), c + P)
                return

    dfs(1, 0, 1, 1, "", 1, 1)
    assert first_fork == (53208, 16)
    assert len(exits) == 16
    dens = [d for _, _, d in exits]
    max_j = max(j for _, j, _ in exits)
    assert max_j == 894235
    print(f"OK left-bounded P<=16 fork tree: first_fork={first_fork} exits={len(exits)} max_j={max_j} density=[{min(dens):.6f}, {max(dens):.6f}]")


if __name__ == "__main__":
    verify_lean_tables()
    verify_diag_scans_and_forks()
    print("ALL UPPER-PRICE AND DIAGONAL-BIAS CHECKS PASSED")
