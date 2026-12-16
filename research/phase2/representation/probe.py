#!/usr/bin/env python3
"""K142 probe: Rule 30 in its right-edge 2-adic frame, read through Stoneham's lens.

Frozen before running. Predictions, counterfactuals and the record search are in
CHAT-LEDGER K142. Run from this directory: python3 -B probe.py > stdout.txt

Parts
  A  identities: the right-edge orbit reproduces the pyramid; the one-carry-layer form of the
     right-edge map; agreement with multiplication by 7 modulo 8; Stoneham's periodic windows.
  B  exact least periods of the right diagonals (edge_periods.c) against kernel-checked kit
     bounds, and the same table for multiplication by 3.
  C  fixed points of Rule 30 and its iterates on rings (the no-affine-recoding corollary).
  D  three Stoneham-fingerprint lenses on five sequences of 2^17 bits:
       S1 Rule 30 centre column (subject)
       S2 bit t of 3^t = floor((3/2)^t) mod 2 (arithmetic model, subject)
       S3 Stoneham alpha_{2,3} binary digits (positive control)
       S4 SHA-256 counter bits (negative control)
       S5 Rule 30 at distance floor(log2(t+1)) from its right edge (internal positive control)
     L1 longest repeated factor; L2 largest reliable continued-fraction partial quotient of the
     number 0.b1b2...; L3 longest run of one digit in base 6.
"""
import hashlib
import json
import math
import os
import random
import subprocess
import sys

import gmpy2
import numpy as np
from gmpy2 import mpz

HERE = os.path.dirname(os.path.abspath(__file__))
N = 1 << 17
SUMMARY = {}


def G(x):
    """Rule 30 in the right-edge frame: bit j = cell at distance j from the right edge."""
    return x ^ ((x << 1) | (x << 2))


# ----------------------------------------------------------------------------------------------
# A. Identities
# ----------------------------------------------------------------------------------------------

def part_a():
    out = {}
    # A1, A2: the right-edge orbit of 1 reproduces direct simulation, and the centre is bit t.
    T = 3000
    width = 2 * T + 5
    row = np.zeros(width, dtype=np.uint8)
    off = T + 2  # index of site 0
    row[off] = 1
    x = 1
    ok_rows = True
    ok_centre = True
    for t in range(T + 1):
        if t > 0:
            new = np.zeros_like(row)
            new[1:-1] = row[:-2] ^ (row[1:-1] | row[2:])
            row = new
            x = G(x)
        # compare every site -T-1..T+1 (outside the cone must be white)
        for i in (-t - 1, -t, 0, t, t + 1):
            k = t - i
            want = (x >> k) & 1 if k >= 0 else 0
            if int(row[off + i]) != want:
                ok_rows = False
        if t % 97 == 0 or t == T:  # full row comparison on a sample of ticks
            bits = np.array([((x >> (t - i)) & 1) if t - i >= 0 else 0
                             for i in range(-T - 1, T + 2)], dtype=np.uint8)
            if not np.array_equal(bits, row[off - T - 1: off + T + 2]):
                ok_rows = False
        if int(row[off]) != ((x >> t) & 1):
            ok_centre = False
    out["A1_orbit_equals_direct_rows_T3000"] = ok_rows
    out["A2_centre_is_bit_t"] = ok_centre

    # A3: G(X) = (X ^ 2X ^ 2(X & 2X)) ^ 4X, i.e. X+2X with one carry layer, then 4X without carry.
    def one_layer(x):
        return (x ^ (x << 1) ^ ((x & (x << 1)) << 1)) ^ (x << 2)
    ok3 = all(G(x) == one_layer(x) for x in range(1 << 16))
    rng = random.Random(142)
    ok3 = ok3 and all(G(x) == one_layer(x) for x in (rng.getrandbits(256) for _ in range(100000)))
    out["A3_one_carry_layer_identity"] = ok3

    # A4: G(X) = 7X mod 8 for every X; first X where they differ mod 16.
    out["A4_G_equals_7X_mod_8"] = all((G(x) - 7 * x) % 8 == 0 for x in range(1 << 16))
    first16 = next(x for x in range(1 << 16) if (G(x) - 7 * x) % 16 != 0)
    out["A4_first_X_differing_mod_16"] = first16

    # A5: bit t of 3^t (masked orbit) equals floor((3/2)^t) mod 2 computed independently.
    y, mask = 1, (1 << 5002) - 1
    ok5 = True
    for t in range(5000):
        if ((y >> t) & 1) != ((3 ** t) // (2 ** t)) % 2:
            ok5 = False
            break
        y = (3 * y) & mask
    out["A5_bit_t_of_3t_equals_floor_three_halves_mod_2_t5000"] = ok5
    return out


# ----------------------------------------------------------------------------------------------
# Sequences
# ----------------------------------------------------------------------------------------------

def seq_rule30_centre_and_log_edge(n):
    """S1 centre bits and S5 bits at distance floor(log2(t+1)) from the right edge."""
    mask = (1 << (n + 2)) - 1
    x = 1
    c = bytearray(n)
    s5 = bytearray(n)
    for t in range(n):
        c[t] = (x >> t) & 1
        s5[t] = (x >> ((t + 1).bit_length() - 1)) & 1
        x = G(x) & mask
    return bytes(c), bytes(s5)


def seq_three_diagonal(n):
    mask = (1 << (n + 2)) - 1
    y = 1
    b = bytearray(n)
    for t in range(n):
        b[t] = (y >> t) & 1
        y = (3 * y) & mask
    return bytes(b)


def seq_stoneham(n, guard=96):
    """Binary digits 1..n of alpha_{2,3} = sum_{k>=1} 1/(3^k 2^(3^k))."""
    acc = mpz(0)
    k = 1
    while 3 ** k < n + guard:
        acc += (mpz(1) << (n + guard - 3 ** k)) // (mpz(3) ** k)
        k += 1
    acc >>= guard
    s = gmpy2.digits(acc, 2).rjust(n, "0")
    assert len(s) == n
    return bytes(int(ch) for ch in s)


def seq_sha(n):
    out = bytearray()
    ctr = 0
    while len(out) < n:
        d = hashlib.sha256(b"rule30reset-K142-control-" + str(ctr).encode()).digest()
        for byte in d:
            for i in range(7, -1, -1):
                out.append((byte >> i) & 1)
        ctr += 1
    return bytes(out[:n])


# ----------------------------------------------------------------------------------------------
# D. Lenses
# ----------------------------------------------------------------------------------------------

def longest_repeat(bits):
    """Length of the longest factor occurring at least twice (overlaps allowed), with positions."""
    n = len(bits)
    MOD = (1 << 61) - 1
    B = 1_000_003
    H = [0] * (n + 1)
    P = [1] * (n + 1)
    for i in range(n):
        H[i + 1] = (H[i] * B + bits[i] + 1) % MOD
        P[i + 1] = (P[i] * B) % MOD

    def has_repeat(L):
        seen = {}
        PL = P[L]
        for i in range(n - L + 1):
            h = (H[i + L] - H[i] * PL) % MOD
            j = seen.get(h)
            if j is None:
                seen[h] = i
            elif bits[j:j + L] == bits[i:i + L]:
                return (j, i)
        return None

    lo, hi, best = 0, n - 1, None
    while lo < hi:
        mid = (lo + hi + 1) // 2
        r = has_repeat(mid)
        if r is not None:
            lo, best = mid, r
        else:
            hi = mid - 1
    return lo, best


def to_int(bits):
    return mpz(gmpy2.mpz("".join("1" if b else "0" for b in bits), 2))


def cf_lens(bits):
    """Partial quotients of x = 0.b1b2...bN that the N bits determine.

    a_{n+1} is kept while q_n * q_{n+1} < 2^(N-4), so that the truncation error 2^-N is far
    below the distance from x to the convergent p_n/q_n."""
    n_bits = len(bits)
    C = to_int(bits)
    num, den = mpz(1) << n_bits, C  # x = C / 2^N in (0,1); expand 2^N / C first (a_0 = 0)
    q_prev, q_cur = mpz(0), mpz(1)   # q_{-1}, q_0
    limit = mpz(1) << (n_bits - 4)
    count = 0
    best_log2, best_index = 0.0, None
    while den != 0:
        a, r = gmpy2.f_divmod(num, den)
        q_next = a * q_cur + q_prev
        if q_cur * q_next >= limit:
            break
        count += 1
        la = float(gmpy2.log2(a)) if a > 1 else 0.0
        if la > best_log2:
            best_log2, best_index = la, count
        q_prev, q_cur = q_cur, q_next
        num, den = den, r
    return {"reliable_partial_quotients": count,
            "max_log2_partial_quotient": round(best_log2, 3),
            "index_of_max": best_index,
            "gauss_kuzmin_median_max_log2": round(math.log2(count / math.log(2) ** 2), 3) if count else None}


def base6_lens(bits):
    n_bits = len(bits)
    C = to_int(bits)
    M = int((n_bits - 64) * math.log(2) / math.log(6))
    D = (C * mpz(6) ** M) >> n_bits
    s = gmpy2.digits(D, 6).rjust(M, "0")
    assert len(s) == M
    best, best_digit, best_pos, run = 1, s[0], 0, 1
    for i in range(1, M):
        run = run + 1 if s[i] == s[i - 1] else 1
        if run > best:
            best, best_digit, best_pos = run, s[i], i - run + 1
    expected = math.log(M * 5 / 6, 6)
    return {"base6_digits": M, "longest_run": best, "digit": best_digit, "start": best_pos,
            "random_expectation_about": round(expected, 2)}


def part_d():
    seqs = {}
    s1, s5 = seq_rule30_centre_and_log_edge(N)
    seqs["S1_rule30_centre"] = s1
    seqs["S2_bit_t_of_3^t"] = seq_three_diagonal(N)
    seqs["S3_stoneham_alpha23"] = seq_stoneham(N)
    seqs["S4_sha256_control"] = seq_sha(N)
    seqs["S5_rule30_log_distance_from_edge"] = s5
    res = {}
    for name, bits in seqs.items():
        L, pos = longest_repeat(bits)
        res[name] = {
            "sha256_of_bits": hashlib.sha256(bits).hexdigest(),
            "ones_fraction": round(sum(bits) / len(bits), 5),
            "L1_longest_repeat": L, "L1_positions": pos,
            "L2": cf_lens(bits),
            "L3": base6_lens(bits),
        }
        print(name, json.dumps(res[name]), flush=True)
    return res, seqs


def stoneham_windows(bits):
    """A6: digits (3^k, 3^(k+1) - 96] of alpha_{2,3} have period 2*3^(k-1) (digit i is bits[i-1])."""
    out = {}
    for k in range(2, 11):
        lo, hi = 3 ** k + 1, min(3 ** (k + 1) - 96, len(bits))
        p = 2 * 3 ** (k - 1)
        if hi - lo + 1 <= p:
            continue
        ok = all(bits[i - 1] == bits[i - 1 + p] for i in range(lo, hi - p + 1))
        out[k] = {"window": [lo, hi], "period": p, "periodic": ok,
                  "complete_cycles_in_window": round((hi - lo + 1) / p, 3)}
    return out


# ----------------------------------------------------------------------------------------------
# B. Exact right-diagonal periods and the multiplication-by-3 table
# ----------------------------------------------------------------------------------------------

def part_b():
    exe = os.path.join("/tmp" if not os.environ.get("K142_BUILD") else os.environ["K142_BUILD"],
                       "k142_edge_periods")
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(HERE, "edge_periods.c")], check=True)
    txt = subprocess.run([exe, "36"], check=True, capture_output=True, text=True).stdout
    E = {}
    for line in txt.splitlines():
        if line.startswith("E "):
            _, j, e = line.split()
            E[int(j)] = int(e)
    known = {j: e for j, e in E.items() if e >= 0}
    checks = {
        "period_gt_(j+1)/2_lt_2^E": all((j + 1) // 2 < 2 ** e for j, e in known.items() if j >= 1),
        "per_upper_E_le_(2j+1)/3": all(e <= (2 * j + 1) // 3 for j, e in known.items() if j >= 2),
        "per_14_E14_le_6": known.get(14, 99) <= 6,
        "per_23_E23_le_8": known.get(23, 99) <= 8,
        "per_upper_half_explicit_E_le_(j+1)/2+3": all(e <= (j + 1) // 2 + 3 for j, e in known.items()),
    }
    gaps = {j: e - (j + 1) // 2 for j, e in known.items()}
    checks["min_E_minus_ceil_half"] = min(gaps.values())
    checks["argmin_E_minus_ceil_half"] = [j for j, g in gaps.items() if g == min(gaps.values())]
    checks["max_E_minus_ceil_half"] = max(gaps.values())
    checks["largest_level_reached"] = max(known)
    # multiplication by 3: least period of bit j of 3^t (bit alone), j = 0..16, by direct search
    three = {}
    for j in range(17):
        L = 1 << (j + 2)
        seq = [((pow(3, t, 1 << (j + 1)) >> j) & 1) for t in range(2 * L)]
        p = 1
        while any(seq[t] != seq[t + p] for t in range(L)):
            p <<= 1
        three[j] = p.bit_length() - 1
    return {"E_rule30": E, "kit_checks": checks, "E_times3": three, "raw_tail": txt.splitlines()[-3:]}


# ----------------------------------------------------------------------------------------------
# C. Fixed points on rings
# ----------------------------------------------------------------------------------------------

def ring_step(x, n):
    mask = np.uint32((1 << n) - 1)
    left = ((x << np.uint32(1)) | (x >> np.uint32(n - 1))) & mask   # bit i <- cell i-1
    right = ((x >> np.uint32(1)) | (x << np.uint32(n - 1))) & mask  # bit i <- cell i+1
    return left ^ (x | right)


def part_c():
    out = {}
    for n in range(1, 23):
        x = np.arange(1 << n, dtype=np.uint32)
        y = ring_step(x, n) if n > 1 else np.zeros_like(x)
        counts = {"F": int(np.count_nonzero(y == x))}
        if n <= 18:
            y2 = ring_step(y, n) if n > 1 else np.zeros_like(x)
            y3 = ring_step(y2, n) if n > 1 else np.zeros_like(x)
            counts["F2"] = int(np.count_nonzero(y2 == x))
            counts["F3"] = int(np.count_nonzero(y3 == x))
        out[str(n)] = counts
    out["fixed_points_match_1_odd_3_even"] = all(out[str(n)]["F"] == (3 if n % 2 == 0 else 1)
                                                 for n in range(1, 23))
    return out


def main():
    print("K142 probe; N =", N, flush=True)
    SUMMARY["A"] = part_a()
    print("A", json.dumps(SUMMARY["A"]), flush=True)
    SUMMARY["C"] = part_c()
    print("C", json.dumps(SUMMARY["C"]), flush=True)
    SUMMARY["B"] = part_b()
    print("B", json.dumps(SUMMARY["B"]), flush=True)
    res, seqs = part_d()
    SUMMARY["D"] = res
    SUMMARY["A6_stoneham_windows"] = stoneham_windows(seqs["S3_stoneham_alpha23"])
    print("A6", json.dumps(SUMMARY["A6_stoneham_windows"]), flush=True)
    print("SUMMARY", json.dumps(SUMMARY, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
