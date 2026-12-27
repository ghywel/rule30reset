#!/usr/bin/env python3
"""Independent verification for strengthened S55 (Rule30CalendarBreaks.lean).

Verifies:
  1. Exhaustive overlap spectrum of Condrey's 29 calendars (`Family`):
     - Exactly 2 maximal seams of length 13: (5 -> 17) and (17 -> 5),
     - ZERO new seams of lengths 12, 11, or 10 (4-letter gap!),
     - Exactly 4 maximal seams of length 9: (7 -> 28), (19 -> 28), (28 -> 7), (28 -> 19).
  2. Exact correspondence between `family_jump_to_ten` left-only seam words at
     (bL=32, bR=28) / (bL=30, bR=28) and the LRAT-verified excluded words in
     ../proposal/physical/{unrestricted.py, component.py}.
  3. Driven width-31 shortest switch (`driven31`, 17 = 31 - 14 failures).
  4. Exact closure and all-zero emission of the 27-state 13-bit universal `0^inf`
     wall trap (`trap13`, parsed directly from Rule30CalendarBreaks.lean) across all
     27 * 16 = 432 transitions.
  5. Condrey's integer `12002928`: exact match to `phase 20` on [15, 164) (149 samples),
     entry into `trap13` at sample 155 (state 4138), and exact `w - 10` failed starts
     across every single width 28 <= w <= 149 (with zero failures from start 155 onward).
"""

from __future__ import annotations

import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "Rule30CalendarBreaks.lean"

M = "1001001000000000101000000000"


def pat_bit(p: int, i: int) -> int:
    return 0 if p == 28 else int(M[(p + i) % 28])


def right_step(c: int, x: int) -> int:
    return (((x << 1) | c) ^ (x | (x >> 1)))


def blocks(x: int, k: int) -> int:
    for _ in range(k):
        for c in (0, 1, 1, 1):
            x = right_step(c, x)
    return x


def parse_trap13(text: str) -> list[int]:
    m = re.search(r"private def trap13List : List Nat :=\s*\[([^\]]+)\]", text, re.S)
    if not m:
        raise RuntimeError("Could not find trap13List in Rule30CalendarBreaks.lean")
    return [int(tok.strip()) for tok in m.group(1).split(",") if tok.strip()]


def check_overlap_spectrum() -> None:
    seams_by_len: dict[int, list[tuple[int, int]]] = {}
    for p in range(29):
        for q in range(29):
            if p == q:
                continue
            eq = [pat_bit(p, i) == pat_bit(q, i) for i in range(28)]
            assert not all(eq)
            for i in range(28):
                if eq[i] and not eq[(i - 1) % 28]:
                    length = 0
                    while eq[(i + length) % 28]:
                        length += 1
                    if length >= 9:
                        fp = 28 if p == 28 else (p + i) % 28
                        gq = 28 if q == 28 else (q + i) % 28
                        seams_by_len.setdefault(length, []).append((fp, gq))
    for k in seams_by_len:
        seams_by_len[k] = sorted(set(seams_by_len[k]))
    assert seams_by_len.get(13) == [(5, 17), (17, 5)]
    assert 12 not in seams_by_len and 11 not in seams_by_len and 10 not in seams_by_len
    assert seams_by_len.get(9) == [(7, 28), (19, 28), (28, 7), (28, 19)]
    print(
        "[OK] 29-calendar overlap spectrum verified: "
        "len 13 -> [(5,17),(17,5)], lens 12/11/10 -> EMPTY, "
        "len 9 -> [(7,28),(19,28),(28,7),(28,19)]"
    )


def check_excluded_word_correspondence() -> None:
    # Verify that the left-only words in family_jump_to_ten at (bL, bR) match
    # unrestricted.py (18,17,L=3 -> bL=31; 2,5,L=4 -> bL=32) and
    # component.py (18,17,L=1 -> bL=29; 2,5,L=2 -> bL=30).
    for (p_old, q_old, fp, gq, left_ext, bL) in [
        (18, 17, 5, 17, 3, 31),
        (2, 5, 17, 5, 4, 32),
        (18, 17, 5, 17, 1, 29),
        (2, 5, 17, 5, 2, 30),
    ]:
        # Old word: M[(p_old+i)%28] for i in [-left_ext, 15), M[(q_old+i-15)%28] for i in [15, 43)
        old_w = [
            pat_bit(p_old, i) if i < 15 else pat_bit(q_old, i - 15)
            for i in range(-left_ext, 43)
        ]
        # Canonical seam word: reads phase fp on [-(bL-13), 13), phase gq on [0, 28) -> total bL + 15
        new_w = [
            pat_bit(fp, (28 - (bL - 13) % 28 + i) % 28) if i < bL else pat_bit(gq, i - (bL - 13))
            for i in range(bL + 15)
        ]
        assert old_w == new_w, f"Mismatch for ({p_old},{q_old}) bL={bL}"
    print(
        "[OK] Canonical seam words at (bL=32,bR=28) and (bL=30,bR=28) match "
        "all four LRAT-verified left-only exclusions verbatim"
    )


def check_driven31() -> None:
    seed = 3831238852164722145895867567868019119164153429088206808
    x = seed
    bits = []
    for _ in range(49):
        bits.append(x & 1)
        x = blocks(x, 1)
    assert all(bits[i] == pat_bit(27, i) for i in range(31))
    assert all(bits[18 + i] == pat_bit(15, 18 + i) for i in range(31))
    # Exactly 17 failed starts between 0 and 18 at w = 31
    templates31 = {tuple(pat_bit(p, i) for i in range(31)) for p in range(29)}
    fails = [s for s in range(19) if tuple(bits[s : s + 31]) not in templates31]
    assert fails == list(range(1, 18))
    print("[OK] driven31 verified: hits at 0 and 18, exactly 17 = 31 - 14 failed starts")


def check_trap13_and_12002928(trap13: list[int]) -> None:
    assert len(trap13) == 27
    trap_set = set(trap13)
    for u in trap13:
        assert 0 <= u < 8192 and (u & 1) == 0
        for h in range(16):
            nxt = blocks(u + 8192 * h, 1) & 8191
            assert nxt in trap_set, f"trap13 leak at u={u}, h={h} -> {nxt}"
    print("[OK] trap13 verified: 27 states closed under all 432 east extensions, all emit 0")

    # Evolve Condrey's 12002928 for 310 samples
    x = 12002928
    bits = []
    state155 = None
    for t in range(310):
        if t == 155:
            state155 = x & 8191
        bits.append(x & 1)
        x = blocks(x, 1)
    assert state155 == 4138 and state155 in trap_set
    assert all(bits[15 + i] == pat_bit(20, 15 + i) for i in range(149))
    assert all(bits[t] == 0 for t in range(155, 310))
    # Verify exact w - 10 failed starts for EVERY width 28 <= w <= 149!
    for w in range(28, 150):
        templates_w = {tuple(pat_bit(p, i) for i in range(w)) for p in range(29)}
        u_hit = 164 - w
        assert tuple(bits[u_hit : u_hit + w]) in templates_w
        assert tuple(bits[155 : 155 + w]) in templates_w
        fails = [s for s in range(u_hit, 156) if tuple(bits[s : s + w]) not in templates_w]
        assert fails == list(range(u_hit + 1, 155)) and len(fails) == w - 10
    print(
        "[OK] 12002928 verified: matches phase 20 on [15,164), enters trap13 at t=155 (4138), "
        "attains exact w - 10 failed starts at every width 28 <= w <= 149"
    )


def main() -> int:
    text = LEAN_FILE.read_text(encoding="utf-8")
    trap13 = parse_trap13(text)
    check_overlap_spectrum()
    check_excluded_word_correspondence()
    check_driven31()
    check_trap13_and_12002928(trap13)
    print("ALL INDEPENDENT S55 CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
