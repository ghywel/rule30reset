"""Independent checks of backward alternating erosion, ether diagonal black hits,
the minimal all-white-wheel driven carpet, and the S58 numerical bounds."""

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def rule(a: int, b: int, c: int) -> int:
    return a ^ (b | c)


def simulate_moving_edge(max_t: int) -> list[list[int]]:
    """Rows b[t][u] for 0 <= t <= max_t and 0 <= u <= 2*t on the single seed."""
    rows = [[1]]
    for t in range(max_t):
        prev = rows[-1]

        def get(idx: int) -> int:
            return prev[idx] if 0 <= idx < len(prev) else 0

        nxt = [rule(get(u - 2), get(u - 1), get(u)) for u in range(2 * (t + 1) + 1)]
        rows.append(nxt)
    return rows


def check_seed_erosion_and_return() -> None:
    rows = simulate_moving_edge(600)
    # Small prefix return at T = 8, p = 2: wheels 0..7 match as 11001000, wheel 8 differs.
    p8 = [rows[8][u] for u in range(9)]
    p10 = [rows[10][u] for u in range(9)]
    assert p8[:8] == [1, 1, 0, 0, 1, 0, 0, 0] and p10[:8] == p8[:8] and p8[8] != p10[8]
    # At T = 8, p = 2, k = 7, black_run_of_return applies on the centre (m = a) from a = 29:
    # 5*(8 + 4*4) + 29 = 149 <= 5*29 + 7 = 152, and 7 + 8 = 15 <= 29, giving 5*L + 21 <= 3*29 + 16 => L <= 16.
    centre = [rows[t][t] for t in range(601)]
    run29 = 0
    while centre[29 + run29] == 1:
        run29 += 1
    assert 5 * (8 + 4 * 4) + 29 <= 5 * 29 + 7 and run29 == 2 and 5 * run29 + 21 <= 3 * 29 + 16

    # Check backward alternating erosion across every black centre run starting at a <= 560.
    runs_checked = 0
    rewinds_checked = 0
    for a in range(1, 561):
        if centre[a] != 1:
            continue
        L = 0
        while a + L <= 600 and centre[a + L] == 1:
            L += 1
        runs_checked += 1
        s = 0
        while s <= a and 3 * s + 1 <= L and L + 2 * s <= a + 1:
            lo = a + 1 - L - 2 * s
            hi = a - 5 * s
            for u in range(lo, hi + 1):
                expected = int(((u + (a - s)) % 2) == ((2 * a) % 2))
                assert rows[a - s][u] == expected, (a, L, s, u)
            rewinds_checked += 1
            s += 1
    assert runs_checked > 200 and rewinds_checked > 250
    print(f"seed checks: T=8,p=2,k=7 return verified (a=29 run={run29} <= 16); "
          f"{runs_checked} black runs and {rewinds_checked} rewinds match altAt")


def check_ethers_and_driven_carpet() -> None:
    # Rule30Ether (7 x 4)
    eth4_row0 = [1, 1, 0, 1, 0, 0, 0]  # check exact Rule30Ether rows by evolving spatial period 7
    # Build all nontrivial spatial-7 temporal-4 orbits directly under Rule 30
    orbits_7_4 = []
    for mask in range(1, (1 << 7) - 1):
        r0 = tuple((mask >> j) & 1 for j in range(7))
        rows = [r0]
        for _ in range(4):
            prev = rows[-1]
            rows.append(tuple(rule(prev[(j - 1) % 7], prev[j], prev[(j + 1) % 7]) for j in range(7)))
        if rows[4] == r0:
            orbits_7_4.append(rows[:4])
    assert len(orbits_7_4) == 28
    max_wait_4 = 0
    min_blacks_28 = 28
    for rows in orbits_7_4:
        for j in range(7):
            for phi in range(4):
                seq = [rows[(phi + r) % 4][(j - r) % 7] for r in range(28)]
                wait = seq.index(1)
                max_wait_4 = max(max_wait_4, wait)
                min_blacks_28 = min(min_blacks_28, sum(seq))
    assert max_wait_4 == 5 and min_blacks_28 == 13

    # Build all nontrivial spatial-12 temporal-3 states under Rule 30 (the 12 shifts of ether3;
    # the remaining 2 non-uniform solutions of evol^3(r) = r are the stationary 01/10 stripes).
    orbits_12_3 = []
    stationary_12 = 0
    for mask in range(1, (1 << 12) - 1):
        r0 = tuple((mask >> j) & 1 for j in range(12))
        rows = [r0]
        for _ in range(3):
            prev = rows[-1]
            rows.append(tuple(rule(prev[(j - 1) % 12], prev[j], prev[(j + 1) % 12]) for j in range(12)))
        if rows[3] == r0:
            if rows[1] == r0:
                stationary_12 += 1
            else:
                orbits_12_3.append(rows[:3])
    assert len(orbits_12_3) == 12 and stationary_12 == 2
    max_wait_3 = 0
    min_blacks_12 = 12
    for rows in orbits_12_3:
        for j in range(12):
            for phi in range(3):
                seq = [rows[(phi + r) % 3][(j - r) % 12] for r in range(12)]
                wait = seq.index(1)
                max_wait_3 = max(max_wait_3, wait)
                min_blacks_12 = min(min_blacks_12, sum(seq))
    assert max_wait_3 == 3 and min_blacks_12 == 3

    # Verify minimal moving-edge periodic carpet with a permanently white wheel has width q = 8, cycle P = 5.
    smallest_q = None
    for q in range(2, 9):
        def step(w: tuple[int, ...]) -> tuple[int, ...]:
            return tuple(rule(w[(i - 2) % q], w[(i - 1) % q], w[i]) for i in range(q))

        for mask in range(1, 1 << q):
            cur = tuple((mask >> i) & 1 for i in range(q))
            seen: dict[tuple[int, ...], int] = {}
            t = 0
            while cur not in seen:
                seen[cur] = t
                cur = step(cur)
                t += 1
            P = t - seen[cur]
            cyc = []
            for _ in range(P):
                cyc.append(cur)
                cur = step(cur)
            if any(any(r) for r in cyc) and any(all(r[j] == 0 for r in cyc) for j in range(q)):
                smallest_q = (q, P)
                break
        if smallest_q is not None:
            break
    assert smallest_q == (8, 5)
    print(f"ethers: 28 states of 7x4 (max wait {max_wait_4}, min density {min_blacks_28}/28); "
          f"12 primitive states of 12x3 (+2 stationary stripes, max wait {max_wait_3}, min density {min_blacks_12}/12); "
          f"minimal white-wheel moving carpet is q={smallest_q[0]}, P={smallest_q[1]}")


def check_numerical_tables() -> None:
    a = 262_144
    assert a.bit_length() - 1 == 18
    # Black run bound at a = 262,144:
    # New: 5*L + 42*18 + 262916 <= 3*a  => L <= (3*262144 - 756 - 262916) // 5 = 104,552
    # Prior (Rule30WhiteSpacing.black_run_loglog_spaced): 5*L + 18*4 <= 3*a + 51 => L <= 157,282
    new_L = (3 * a - 42 * 18 - 262_916) // 5
    old_L = (3 * a + 51 - 18 * 4) // 5
    assert new_L == 104_552 and old_L == 157_282 and old_L - new_L == 52_730

    # Coupled periodic centre entry at T = 262,144:
    n_0011 = ((a - 14 * 18 - 87_662 + 3) // 4) * 4
    n_001 = a - 14 * 18 - 87_606  # already 1 mod 3
    n_011 = ((a - 14 * 18 - 87_210 + 2) // 3) * 3
    assert n_0011 == 174_232 and n_0011 % 4 == 0
    assert n_001 == 174_286 and n_001 % 3 == 1
    assert n_011 == 174_684 and n_011 % 3 == 0

    # Driven masked window at p = 3, onset a3 = 2^(2*3 + 1 + 18) = 2^25 = 33,554,432:
    a3 = 1 << 25
    deficit_p3 = 87_810 + 14 * 25 - 14 * 25 - 2 * 3 * (4 ** 3)
    assert a3 == 33_554_432 and deficit_p3 == 87_426
    print(f"numbers at 2^18: black-run cap {new_L} vs {old_L} (saves {old_L - new_L}); "
          f"coupled entry N={{0011:{n_0011}, 001:{n_001}, 011:{n_011}}}; "
          f"p=3 masked deficit at 2^25 is {deficit_p3}")


if __name__ == "__main__":
    check_seed_erosion_and_return()
    check_ethers_and_driven_carpet()
    check_numerical_tables()
