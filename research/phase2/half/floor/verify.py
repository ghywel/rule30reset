#!/usr/bin/env python3
"""Independent verification for Rule30BulkLowerDensity.lean.

Parses the committed certificate arrays (vtM5, vsM5, vtM6, vsM6) and attaining
orbits (wave25Bits, ether7Rows) directly from Rule30BulkLowerDensity.lean and
checks:
  1. 2x6 (M = 5, floor 12/25) and 2x7 (M = 6, floor 13/28) 2D potential
     inequalities across all valid patches.
  2. Exact Rule 30 evolution, periodicity, excluded white runs, and attaining
     densities of altZ (1/2), wave25Row (12/25), and ether7Row (13/28).
  3. Exhaustive 1024-case period-5 westward 1 0^6 exclusion.
  4. Exact quadratic potential quadPot(r, k) identities for r = 2..30.
  5. Direct finite-rectangle checks of the imbalance identity, local/global
     density inequalities, and settled western-strip bounds on the single seed
     and deterministic pseudo-random initial rows.
"""

from __future__ import annotations

import pathlib
import random
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "Rule30BulkLowerDensity.lean"


def rule30(a: int, b: int, c: int) -> int:
    return a ^ (b | c)


def has_zero_run(val: int, width: int, run_len: int) -> bool:
    cur = 0
    for j in range(width):
        if (val >> j) & 1:
            cur = 0
        else:
            cur += 1
            if cur >= run_len:
                return True
    return False


def step_interior(width: int, r0: int, b0: int, bL: int) -> int:
    r1 = (b0 & 1) | ((bL & 1) << (width - 1))
    for j in range(1, width - 1):
        a = (r0 >> (j - 1)) & 1
        b = (r0 >> j) & 1
        c = (r0 >> (j + 1)) & 1
        if rule30(a, b, c):
            r1 |= 1 << j
    return r1


def encode_edge(w_edge: int, e0: int, e1: int) -> int:
    return (e0 * 4) + (e1 & 1) + 2 * ((e1 >> (w_edge - 1)) & 1)


def parse_nat_array(text: str, name: str) -> list[int]:
    m = re.search(
        rf"def\s+{re.escape(name)}\s*:\s*Array\s+Nat\s*:=\s*#\[([^\]]+)\]",
        text,
        re.S,
    )
    if not m:
        raise RuntimeError(f"Could not find Array Nat {name} in {LEAN_FILE.name}")
    return [int(tok.strip(), 0) for tok in m.group(1).split(",") if tok.strip()]


def parse_nat_def(text: str, name: str) -> int:
    m = re.search(rf"def\s+{re.escape(name)}\s*:\s*Nat\s*:=\s*([^\s]+)", text)
    if not m:
        raise RuntimeError(f"Could not find Nat {name} in {LEAN_FILE.name}")
    return int(m.group(1), 0)


def check_2d_cert(
    label: str,
    width: int,
    run_len: int,
    P: int,
    Q: int,
    Mt: int,
    Ms: int,
    vt: list[int],
    vs: list[int],
) -> None:
    assert len(vt) == 1 << width, f"{label}: bad vt len {len(vt)}"
    assert len(vs) == 1 << (width + 1), f"{label}: bad vs len {len(vs)}"
    assert max(vt) <= Mt, f"{label}: max(vt)={max(vt)} > {Mt}"
    assert max(vs) <= Ms, f"{label}: max(vs)={max(vs)} > {Ms}"
    mask = (1 << (width - 1)) - 1
    patches = 0
    tight = 0
    min_slack = None
    for r0 in range(1 << width):
        if has_zero_run(r0, width, run_len):
            continue
        for b0 in (0, 1):
            for bL in (0, 1):
                r1 = step_interior(width, r0, b0, bL)
                if has_zero_run(r1, width, run_len):
                    continue
                patches += 1
                eL = encode_edge(width - 1, r0 & mask, r1 & mask)
                eR = encode_edge(width - 1, r0 >> 1, r1 >> 1)
                lhs = P + vt[r0] + vs[eL]
                rhs = Q * (r0 & 1) + vt[r1] + vs[eR]
                slack = rhs - lhs
                assert slack >= 0, f"{label}: violation at r0={r0} r1={r1}: {lhs} > {rhs}"
                if min_slack is None or slack < min_slack:
                    min_slack = slack
                if slack == 0:
                    tight += 1
    print(
        f"[OK] {label}: 2x{width} cert verified on {patches} valid patches "
        f"(max vt={max(vt)}/{Mt}, max vs={max(vs)}/{Ms}, min slack={min_slack}, tight={tight})"
    )


def check_orbits(wave25_bits: int, ether7_rows: list[int]) -> None:
    # 1. altZ (1/2)
    alt = [i & 1 for i in range(2)]
    nxt = [rule30(alt[(i - 1) % 2], alt[i], alt[(i + 1) % 2]) for i in range(2)]
    assert nxt == alt and sum(alt) == 1
    print("[OK] altZ: period 1, max 0-run 1, density 1/2")

    # 2. WAVE25 (12/25)
    w = [(wave25_bits >> i) & 1 for i in range(25)]
    for i in range(25):
        assert rule30(w[(i - 1) % 25], w[i], w[(i + 1) % 25]) == w[(i + 10) % 25]
    # 5 steps shift by 50 == 0 mod 25
    cur = w[:]
    for _ in range(5):
        cur = [rule30(cur[(i - 1) % 25], cur[i], cur[(i + 1) % 25]) for i in range(25)]
    assert cur == w
    # Max white run on cyclic 25-bit word
    doubled = w + w
    max_z = 0
    run = 0
    for bit in doubled:
        run = 0 if bit else run + 1
        max_z = max(max_z, run)
    assert max_z == 5 and sum(w) == 12
    print(
        f"[OK] WAVE25 ({''.join(str(b) for b in w)}): shift +10/tick, period 5, "
        f"max 0-run {max_z}, exact density {sum(w)}/25"
    )

    # 3. ether7 (13/28)
    assert len(ether7_rows) == 4
    grid = [[(row >> i) & 1 for i in range(7)] for row in ether7_rows]
    for t in range(4):
        nxt_row = [rule30(grid[t][(i - 1) % 7], grid[t][i], grid[t][(i + 1) % 7]) for i in range(7)]
        assert nxt_row == grid[(t + 1) % 4]
    max_z7 = 0
    total_b7 = 0
    for row in grid:
        total_b7 += sum(row)
        run = 0
        for bit in row + row:
            run = 0 if bit else run + 1
            max_z7 = max(max_z7, run)
    assert max_z7 == 6 and total_b7 == 13
    print(
        f"[OK] ether7: 7x4 torus, period 4, max 0-run {max_z7}, "
        f"exact density {total_b7}/28"
    )


def check_period5_west() -> None:
    def west_step(c0: int, c1: int) -> int:
        rot = (c0 >> 1) | ((c0 & 1) << 4)
        return rot ^ (c0 | c1)

    hits = 0
    for c0 in range(32):
        for c1 in range(32):
            a1 = west_step(c0, c1)
            a2 = west_step(a1, c0)
            a3 = west_step(a2, a1)
            a4 = west_step(a3, a2)
            a5 = west_step(a4, a3)
            a6 = west_step(a5, a4)
            a7 = west_step(a6, a5)
            a8 = west_step(a7, a6)
            if (
                (a8 & 1) == 1
                and (a7 & 1) == 0
                and (a6 & 1) == 0
                and (a5 & 1) == 0
                and (a4 & 1) == 0
                and (a3 & 1) == 0
                and (a2 & 1) == 0
            ):
                hits += 1
    assert hits == 0
    print("[OK] P=5 westward check: 0 / 1024 pairs produce 1 0^6")


def check_quad_pot() -> None:
    def quad_pot(r: int, k: int) -> int:
        if k == 0:
            return 0
        if k % 2 == 0:
            m = k // 2
            return 3 * m * (r - m)
        m = (k - 1) // 2
        return (r - 2) + 3 * m * (r - 1 - m)

    def imb_w(k: int) -> int:
        return 0 if k <= 1 else k - 3

    for r in range(2, 31):
        for k in range(0, 2 * r + 1):
            v = quad_pot(r, k)
            assert 0 <= v <= 3 * r * r
            if k >= 1:
                lhs = quad_pot(r, max(0, k - 2)) - quad_pot(r, k)
                rhs = (r + 1) * imb_w(k) - (r - 2) * k
                assert lhs == rhs
    print("[OK] quadPot(r, k) exact telescoping identity and bounds verified for r = 2..30")


def check_finite_simulations() -> None:
    # Single seed evolution up to T = 160
    T = 160
    width = 2 * T + 20
    off = T + 10
    rows = [[0] * width for _ in range(T + 1)]
    rows[0][off] = 1
    for t in range(T):
        prev = rows[t]
        cur = rows[t + 1]
        for i in range(1, width - 1):
            cur[i] = rule30(prev[i - 1], prev[i], prev[i + 1])

    # Check exact 2D imbalance bounds on 20 rectangles in the single seed
    rng = random.Random(20261226)
    for _ in range(20):
        S = rng.randint(5, 80)
        N = rng.randint(10, 60)
        p = rng.randint(-S + 5, S - 5)
        K = rng.randint(5, 40)
        B = sum(rows[S + t][off + p + j] for t in range(N) for j in range(K))
        c100 = 0
        c000 = 0
        for t in range(N):
            for j in range(K):
                a = rows[S + t][off + p + j - 1]
                b = rows[S + t][off + p + j]
                c = rows[S + t][off + p + j + 1]
                if a == 1 and b == 0 and c == 0:
                    c100 += 1
                if a == 0 and b == 0 and c == 0:
                    c000 += 1
        assert abs((2 * B - K * N) - (c100 - c000)) <= K + N

    # Check settled western strip on single seed: moving diagonals 0..19 settle to period 8 by t=64
    # Moving diagonal j at tick t is cell (j - t) -> index off + j - t.
    K_strip, P_strip, S_strip = 18, 8, 64
    for t in range(S_strip, T - P_strip):
        assert rows[t][off - t] == 1
        for j in range(K_strip):
            assert rows[t + P_strip][off + j - (t + P_strip)] == rows[t][off + j - t]
    # Check no 0^(2P+1) inside the settled strip
    for t in range(S_strip + P_strip, T):
        for a in range(-t, K_strip - 2 * P_strip - t):
            assert any(rows[t][off + a + j] == 1 for j in range(2 * P_strip + 1))

    # Check local bulk lower bounds on random rows
    for trial in range(10):
        w = 180
        grid = [[rng.randint(0, 1) for _ in range(w)]]
        for _ in range(60):
            prev = grid[-1]
            grid.append([rule30(prev[(i - 1) % w], prev[i], prev[(i + 1) % w]) for i in range(w)])
        # Measure max white run in [0, 60) x [0, w)
        max_run = 0
        for row in grid:
            cur = 0
            for bit in row + row:
                cur = 0 if bit else cur + 1
                max_run = max(max_run, cur)
        r = max(2, (max_run + 1) // 2)
        S, N, p, K = 5, 45, 40, 80
        B = sum(grid[S + t][(p + j) % w] for t in range(N) for j in range(K))
        lhs = 3 * K * N
        rhs = (
            (r + 4) * B
            + (3 * r * r + r + 1) * K
            + (6 * r * r * r + 28 * r * r + r + 1) * N
        )
        assert lhs <= rhs, f"trial {trial}: {lhs} > {rhs}"
    print(
        "[OK] Finite simulations verified: single-seed 2D imbalance (20 rects), "
        "western-strip period-8 ceiling, and 10 random-start all-r lower bounds"
    )


def main() -> int:
    text = LEAN_FILE.read_text(encoding="utf-8")
    vt5 = parse_nat_array(text, "vtM5")
    vs5 = parse_nat_array(text, "vsM5")
    vt6 = parse_nat_array(text, "vtM6")
    vs6 = parse_nat_array(text, "vsM6")
    wave25_bits = parse_nat_def(text, "wave25Bits")
    ether7_rows = parse_nat_array(text, "ether7Rows")

    check_2d_cert("M=5 (NoWhiteRun 6, 12/25)", 6, 6, 12, 25, 30, 31, vt5, vs5)
    check_2d_cert("M=6 (NoWhiteRun 7, 13/28)", 7, 7, 13, 28, 48, 30, vt6, vs6)
    check_orbits(wave25_bits, ether7_rows)
    check_period5_west()
    check_quad_pot()
    check_finite_simulations()
    print("ALL INDEPENDENT CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
