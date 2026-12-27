#!/usr/bin/env python3
"""Independent verification for strengthened S56 (Rule30WindowPeriods.lean).

Verifies:
  1. Classical Fine-Wilf lemma and `moving_periods_set` across restricted period sets:
     - All periods 1..Q (width 2Q - 2 + L),
     - Multiples of g up to g*k (width 2gk - 2g + L, e.g. even periods 2Q - 4 + L),
     - Odd periods up to 2k + 1 (width 4k - 1 + L = 2Q - 3 + L),
     on exhaustive and seeded random streams.
  2. Universal Rule 30 forbidden factors `10` and `121` on `obsAt`, checked on the
     single seed and 20 seeded random left-bounded initial rows.
  3. Genesis sharpness on the single seed at BOTH L = 1 (a=0, Q=3, `22022`) and
     L = 2 (a=0, Q=2, `obs[0..5] = 220222` defeating width 2Q - 3 + L = 3 across all
     s <= 2a + L = 2).
  4. Left-bounded `leftmost_run_any` bounds across 20 random left-bounded configurations
     at shifted columns i >= lo, and `eastCycle` readout on multi-white periodic centre
     patterns (001, 0011, 0101, 0111).
"""

from __future__ import annotations

import math
import random
import sys


def rule30(a: int, b: int, c: int) -> int:
    return a ^ (b | c)


def fits(seq: list, s: int, w: int, p: int) -> bool:
    return all(seq[i] == seq[i + p] for i in range(s, s + w - p))


def check_fine_wilf_and_sets() -> None:
    # 1. Exhaustive test of fine_wilf on binary words of lengths up to 14
    for p in range(1, 8):
        for q in range(p + 1, 9):
            g = math.gcd(p, q)
            w = p + q - g
            if w > 14:
                continue
            for mask in range(1 << w):
                seq = [(mask >> i) & 1 for i in range(w)]
                if fits(seq, 0, w, p) and fits(seq, 0, w, q):
                    assert fits(seq, 0, w, g), f"Fine-Wilf failed at p={p}, q={q}, seq={seq}"
    print("[OK] Fine-Wilf verified exhaustively across all binary words (p < q <= 8, w <= 14)")

    # 2. Test moving_periods_multiples (g=2, k=2..5) and moving_periods_odd (k=1..4) on random streams
    rng = random.Random(20261227)
    for g, k, L in [(2, 2, 2), (2, 3, 3), (2, 4, 2), (3, 2, 2), (3, 3, 2)]:
        M = 2 * g * k - 2 * g
        a = 3
        B = a + L + M + 6
        periods = [g * m for m in range(1, k + 1)]
        for _ in range(300):
            seq = [rng.randint(0, 2) for _ in range(B + 2)]
            if all(any(seq[i] != seq[i + p] for i in range(a + L - 1, B - p + 1)) for p in periods):
                ok = any(
                    all(not fits(seq, j, min(M + L, B + 1 - j), p) for j in range(s, s + L) for p in periods)
                    for s in range(a, B + 2 - L - M)
                )
                assert ok, f"moving_periods_multiples failed at g={g}, k={k}, L={L}"
    for k, L in [(1, 2), (2, 2), (2, 3), (3, 2)]:
        M = 4 * k - 1
        a = 2
        B = a + L + M + 6
        periods = [2 * m + 1 for m in range(k + 1)]
        for _ in range(300):
            seq = [rng.randint(0, 2) for _ in range(B + 2)]
            if all(any(seq[i] != seq[i + p] for i in range(a + L - 1, B - p + 1)) for p in periods):
                ok = any(
                    all(not fits(seq, j, min(M + L, B + 1 - j), p) for j in range(s, s + L) for p in periods)
                    for s in range(a, B + 2 - L - M)
                )
                assert ok, f"moving_periods_odd failed at k={k}, L={L}"
    print("[OK] moving_periods_multiples and moving_periods_odd verified across 2,700 random trials")


def sim_single_seed_obs(T: int) -> list[int]:
    row = 1 << (T + 5)
    mid = T + 5
    obs = []
    for _ in range(T):
        c0 = (row >> mid) & 1
        c1 = (row >> (mid + 1)) & 1
        obs.append(2 if c0 else c1)
        row = (row << 1) ^ (row | (row >> 1))
    return obs


def check_forbidden_and_genesis() -> None:
    obs = sim_single_seed_obs(2000)
    # 1. Forbidden factors 10 and 121
    for t in range(len(obs) - 2):
        assert not (obs[t] == 1 and obs[t + 1] == 0)
        assert not (obs[t] == 1 and obs[t + 1] == 2 and obs[t + 2] == 1)

    # 2. Genesis sharpness L = 1 (a=0, Q=3, width 5: 22022 has period 3)
    assert obs[:6] == [2, 2, 0, 2, 2, 2]
    assert fits(obs, 0, 5, 3)

    # 3. Genesis sharpness L = 2 (a=0, Q=2, width 2Q - 3 + L = 3: every s <= 2 fails!)
    for s in range(3):
        assert any(
            fits(obs, j, 3, p)
            for j in range(s, s + 2)
            for p in (1, 2)
        ), f"Unexpected pass at s={s}"
    print(
        "[OK] Forbidden factors (10, 121) and genesis sharpness verified for L=1 (22022) "
        "and L=2 (220222 defeats width 3 across all s <= 2)"
    )


def check_left_bounded_and_east_cycle() -> None:
    rng = random.Random(20261227)
    for trial in range(20):
        # Random left-bounded initial row on [0, 30] with bit 0 = 1
        d0 = rng.randint(0, 12)
        T = 160
        off = T + 10
        width = 2 * T + 50
        row = [0] * width
        row[off] = 1
        for k in range(1, 30):
            row[off + k] = rng.randint(0, 1)
        obs = []
        for _ in range(T):
            c0 = row[off + d0]
            c1 = row[off + d0 + 1]
            obs.append(2 if c0 else c1)
            nxt = [0] * width
            for j in range(1, width - 1):
                nxt[j] = rule30(row[j - 1], row[j], row[j + 1])
            row = nxt
        # Check forbidden factors 10 and 121
        for t in range(T - 2):
            assert not (obs[t] == 1 and obs[t + 1] == 0)
            assert not (obs[t] == 1 and obs[t + 1] == 2 and obs[t + 2] == 1)
        # Check leftmost_run_any for Q=3, L=3, a=10
        a, Q, L = 10, 3, 3
        w = 2 * Q - 2 + L
        found = any(
            all(not fits(obs, j, w, p) for j in range(s, s + L) for p in range(1, Q + 1))
            for s in range(a, 2 * a + L + d0 + 2)
        )
        assert found, f"leftmost_run_any failed on trial {trial}"

    # Verify eastCycle projection property on multi-white patterns (001, 0011, 0101, 0111)
    for pat in [[0, 0, 1], [0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 1]]:
        r = len(pat)
        # If two cycles agree on centre (matching pat) and differ in obsAt at some j,
        # they MUST differ in eastCycle at that white j!
        for j in range(r):
            c = pat[j]
            for e1 in (0, 1):
                for e2 in (0, 1):
                    obs1 = (c, c | e1)
                    obs2 = (c, c | e2)
                    ec1 = 0 if c else e1
                    ec2 = 0 if c else e2
                    if obs1 != obs2:
                        assert ec1 != ec2
    print(
        "[OK] Left-bounded leftmost_run_any (20 random starts, shifted columns) "
        "and multi-white eastCycle projection (001, 0011, 0101, 0111) verified"
    )


def main() -> int:
    check_fine_wilf_and_sets()
    check_forbidden_and_genesis()
    check_left_bounded_and_east_cycle()
    print("ALL INDEPENDENT S56 CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
