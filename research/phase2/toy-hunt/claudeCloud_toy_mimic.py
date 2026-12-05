#!/usr/bin/env python3
"""Toy-model hunt: a follow-up look at the slaved rules outside the mirror family.  Written AFTER the registered
runs of K129 and after their scoring; not registered; reported as an extra.

Why: the registered census calls a centre column "rich" when at least half of all 729 words of length six occur.
Prediction C4 (no rule outside the mirror family is rich and slaved) held.  But some slaved rules outside the
mirror family have a centre column that looks busy by eye and uses 127 of the 729 words.  This script says what
they are.

Usage: claudeCloud_toy_mimic.py STAGE2_DIR OUT_DIR [T]
  STAGE2_DIR  the directory holding P3s2.part?.tsv as written by claudeCloud_toy_run.sh
  OUT_DIR     receives P3.stage2.slaved-busy-looking.tsv; the summary (JSON) goes to standard output
  T           ticks for the long run of the showcase rule (default 20000)

M1  Counts.  Among the stage-2 rules of P3 (three colours, one-to-one in the west input, 2,048 ticks) that are
    slaved, not periodic and outside the mirror family: how many look busy by a second, looser test
    (in the second half of the run the share of nonzero cells is between 0.25 and 0.75 and no colour repeats for
    more than 16 ticks), and how many words of length six they use.
M2  "Rule 90 on pairs".  A rule contains it for the colour pair (A, B) when its table has
        f(0,0,0)=0  f(0,0,A)=A  f(A,B,0)=A  f(A,B,A)=0  f(B,0,0)=B  f(0,A,B)=B  f(B,A,B)=0.
    Then rows made of 0 and of pairs "AB" (left members on every second site) evolve as Rule 90 acting on the
    pairs: a pair is present at the next tick exactly when one of its two neighbours was.  Counted: the rules of
    M1 that contain it.  For the 127-word rules: whether sites -3..3 fit the pair phase at every tick from T/4 on
    (T = 1,600), and where the leftmost cell outside the phase (the front) stands at ticks 400, 800 and 1,599.
M3  The showcase rule, code 021405020.  The seven table entries; a run of T ticks: the front at every tick,
    whether sites -1..2 always fit the pair phase, the east neighbour as a function of the centre now and one tick
    later, and the census reading of the centre column.
M4  A second kind, code 005300500: colour 1 lives only on the east edge and the rest is Rule 150 on colours 0
    and 2.  Checks the identity  e(t) = NOT( c(t-2) XOR c(t-1) XOR c(t) )  (2 read as 1) and the period-three
    cell behind the edge.
"""
import collections
import glob
import json
import os
import sys

import numpy as np

PERM = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]


def table(code):
    p = [int(ch) for ch in code]
    f = np.zeros((3, 3, 3), dtype=np.uint8)
    for l in range(3):
        for c in range(3):
            for r in range(3):
                f[l, c, r] = PERM[p[3 * c + r]][l]
    return f


def pair_law(f, A, B):
    return (f[0, 0, 0] == 0 and f[0, 0, A] == A and f[A, B, 0] == A and f[A, B, A] == 0 and f[B, 0, 0] == B
            and f[0, A, B] == B and f[B, A, B] == 0)


def in_phase(x, idx, t, A, B, q):
    """Cell by cell: does the row fit the pair phase with left members on sites of parity q + t?"""
    par = (idx + t) % 2 == q
    left = np.roll(x, 1)
    right = np.roll(x, -1)
    return (x == 0) | ((x == A) & par & (right == B)) | ((x == B) & ~par & (left == A))


def step(f, x):
    n = np.zeros_like(x)
    n[1:-1] = f[x[:-2], x[1:-1], x[2:]]
    return n


def read_stage2(d):
    rows = []
    for fn in sorted(glob.glob(os.path.join(d, "P3s2.part?.tsv"))):
        hdr = None
        for line in open(fn):
            if line.startswith("#"):
                continue
            p = line.rstrip("\n").split("\t")
            if p[0] == "fam":
                hdr = p
                continue
            rows.append(dict(zip(hdr, p)))
    return rows, hdr


def fronts(code, A, B, T, marks):
    """Front (leftmost site >= -t outside the pair phase) at the marked ticks, and whether sites -3..3 fit the
    phase at every tick from T/4 on, for the better of the two parities."""
    f = table(code)
    W = T + 4
    x = np.zeros(2 * W + 1, dtype=np.uint8)
    x[W] = 1
    idx = np.arange(2 * W + 1) - W
    always = [True, True]
    fr = [{}, {}]
    for t in range(T):
        if t in marks or t >= T // 4:
            for q in (0, 1):
                ok = in_phase(x, idx, t, A, B, q)
                if t >= T // 4 and not ok[W - 3:W + 4].all():
                    always[q] = False
                if t in marks:
                    bad = np.flatnonzero(~ok[W - t:])
                    fr[q][t] = int(bad[0]) - t if len(bad) else None
        x = step(f, x)
    q = 0 if always[0] else 1
    return always[q], [fr[q][t] for t in marks]


def census_words(c, k, length):
    half = np.asarray(c[len(c) // 2:], dtype=np.int64)
    codes = np.zeros(len(half) - length + 1, dtype=np.int64)
    for j in range(length):
        codes = codes * k + half[j:len(half) - length + 1 + j]
    return int(len(np.unique(codes)))


def showcase(code, A, B, T):
    f = table(code)
    out = {"code": code, "pair": [A, B], "contains_rule90_on_pairs": bool(pair_law(f, A, B)),
           "table_entries_used": {"f(0,0,0)": int(f[0, 0, 0]), "f(0,0,%d)" % A: int(f[0, 0, A]),
                                  "f(%d,%d,0)" % (A, B): int(f[A, B, 0]), "f(%d,%d,%d)" % (A, B, A): int(f[A, B, A]),
                                  "f(%d,0,0)" % B: int(f[B, 0, 0]), "f(0,%d,%d)" % (A, B): int(f[0, A, B]),
                                  "f(%d,%d,%d)" % (B, A, B): int(f[B, A, B])}}
    W = T + 4
    x = np.zeros(2 * W + 1, dtype=np.uint8)
    x[W] = 1
    idx = np.arange(2 * W + 1) - W
    c = np.zeros(T, dtype=np.uint8)
    e = np.zeros(T, dtype=np.uint8)
    w = np.zeros(T, dtype=np.uint8)
    D = np.zeros(T, dtype=np.int64)
    centre_ok = np.zeros(T, dtype=bool)
    q = None
    for t in range(T):
        c[t], e[t], w[t] = x[W], x[W + 1], x[W - 1]
        if q is None and t >= 1:
            q = 0 if in_phase(x, idx, t, A, B, 0)[W - t:W].all() else 1
        ok = in_phase(x, idx, t, A, B, q if q is not None else 0)
        bad = np.flatnonzero(~ok[W - t:])
        D[t] = int(bad[0]) - t if len(bad) else t + 1
        centre_ok[t] = ok[W - 1:W + 3].all()
        x = step(f, x)
    out["ticks"] = T
    out["parity_of_left_members"] = "site + tick even" if q == 0 else "site + tick odd"
    first_ok = int(np.flatnonzero(~centre_ok)[-1]) + 1 if (~centre_ok).any() else 0
    out["sites_-1_to_2_fit_the_pair_phase_from_tick"] = first_ok
    t0 = max(first_ok, 16)
    out["front"] = {"at_tick": {str(t): int(D[t]) for t in (100, 1000, 5000, 10000, T - 1) if t < T},
                    "speed_overall": round(float(D[T - 1]) / (T - 1), 4),
                    "smallest_from_tick_%d_on" % t0: int(D[t0:].min()),
                    "tick_of_smallest": int(t0 + D[t0:].argmin()),
                    "step_min": int(np.diff(D[1:]).min()), "step_max": int(np.diff(D[1:]).max()),
                    "largest_backward_excursion": int((D[1:] - np.minimum.accumulate(D[1:][::-1])[::-1]).max())}
    out["front_sampled_every_20_ticks"] = [int(v) for v in D[::20]]
    g = collections.defaultdict(set)
    for t in range(t0, T - 1):
        g[(int(c[t]), int(c[t + 1]))].add(int(e[t]))
    out["east_as_function_of_centre_now_and_next"] = {"%d%d" % k: sorted(v) for k, v in sorted(g.items())}
    out["east_function_conflicts"] = int(sum(len(v) > 1 for v in g.values()))
    tri = collections.Counter(zip(w[t0:].tolist(), c[t0:].tolist(), e[t0:].tolist()))
    out["west_centre_east_triples_seen"] = {"%d%d%d" % k: int(v) for k, v in sorted(tri.items())}
    half = c[T // 2:]
    runs = np.diff(np.flatnonzero(np.concatenate(([True], half[1:] != half[:-1], [True]))))
    out["centre"] = {"share_nonzero_second_half": round(float((half != 0).mean()), 4),
                     "longest_run_of_one_colour": int(runs.max()),
                     "words_of_length": {str(k): census_words(c, 3, k) for k in (1, 2, 3, 4, 5, 6, 8, 10)}}
    per = 0
    n = T
    for lam in range(1, n // 8 + 1):
        if np.array_equal(c[n // 2:n - lam], c[n // 2 + lam:n]):
            per = lam
            break
    out["centre"]["period_found"] = per
    return out


def affine_example(code, T):
    f = table(code)
    W = T + 4
    x = np.zeros(2 * W + 1, dtype=np.uint8)
    x[W] = 1
    c = np.zeros(T, dtype=np.uint8)
    e = np.zeros(T, dtype=np.uint8)
    ones_off_edge = 0
    behind = []
    for t in range(T):
        c[t], e[t] = x[W], x[W + 1]
        if t >= 2:
            ones_off_edge += int((x[:W + t - 1] == 1).sum())
            behind.append(int(x[W + t - 1]))
        x = step(f, x)
    cb, eb = (c == 2).astype(np.uint8), (e == 2).astype(np.uint8)
    t0 = 8
    bad = int(np.count_nonzero(eb[t0:] != (1 ^ cb[t0 - 2:T - 2] ^ cb[t0 - 1:T - 1] ^ cb[t0:])))
    per3 = all(behind[i] == behind[i + 3] for i in range(len(behind) - 3))
    half = cb[T // 2:]
    return {"code": code, "ticks": T, "cells_of_colour_1_west_of_the_last_two_sites": ones_off_edge,
            "cell_behind_the_edge_has_period_three": bool(per3), "cell_behind_the_edge_first_six": behind[:6],
            "identity_mismatches_from_tick_8": bad,
            "centre": {"share_of_colour_2_second_half": round(float(half.mean()), 4),
                       "binary_words_of_length_10": census_words(cb, 2, 10), "possible": 1024}}


def main():
    d, outdir = sys.argv[1], sys.argv[2]
    T = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
    out = {}
    rows, hdr = read_stage2(d)
    nm = [r for r in rows if int(r["slaveL"]) > 0 and int(r["per"]) == 0 and r["sym"] != "1"]
    busy = [r for r in nm if int(r["quiet"]) <= 16 and 0.25 <= float(r["dens"]) <= 0.75]
    m1 = {"stage2_rules_read": len(rows), "slaved_not_periodic_outside_mirror": len(nm),
          "most_words_of_729": max(int(r["words"]) for r in nm),
          "busy_looking": len(busy),
          "busy_looking_by_words": {"under_30": sum(int(r["words"]) < 30 for r in busy),
                                    "30_to_59": sum(30 <= int(r["words"]) < 60 for r in busy),
                                    "60_to_126": sum(60 <= int(r["words"]) < 127 for r in busy),
                                    "127": sum(int(r["words"]) == 127 for r in busy)},
          "with_127_words": sum(int(r["words"]) == 127 for r in nm),
          "with_73_words_or_more": sum(int(r["words"]) >= 73 for r in nm),
          "kinds_of_busy_looking": dict(collections.Counter(
              ("permutes east too" if r["rperm"] == "1" else "west only") + ", " +
              ("west spreads" if int(r["westB"]) > int(r["westA"]) > 0 else "west still") for r in busy))}
    listed = [r for r in busy if int(r["words"]) >= 60]
    with open(os.path.join(outdir, "P3.stage2.slaved-busy-looking.tsv"), "w") as fh:
        fh.write("\t".join(hdr) + "\n")
        for r in listed:
            fh.write("\t".join(r[h] for h in hdr) + "\n")
    m1["rows_written_to_P3.stage2.slaved-busy-looking.tsv"] = len(listed)
    out["M1_counts"] = m1

    def which_pair(code):
        f = table(code)
        return [(A, B) for A, B in ((1, 2), (2, 1)) if pair_law(f, A, B)]

    withlaw = [r for r in nm if which_pair(r["code"])]
    m2 = {"slaved_rules_containing_rule90_on_pairs": len(withlaw),
          "of_them_busy_looking": sum(1 for r in withlaw if r in busy) if len(withlaw) < 5000 else None,
          "their_word_counts": {"under_60": sum(int(r["words"]) < 60 for r in withlaw),
                                "60_to_126": sum(60 <= int(r["words"]) < 127 for r in withlaw),
                                "127": sum(int(r["words"]) == 127 for r in withlaw)}}
    if m2["of_them_busy_looking"] is None:
        bset = set(r["idx"] for r in busy)
        m2["of_them_busy_looking"] = sum(1 for r in withlaw if r["idx"] in bset)
    top = [r for r in nm if int(r["words"]) == 127]
    marks = (400, 800, 1599)
    res = []
    nolaw = 0
    for r in top:
        ps = which_pair(r["code"])
        if not ps:
            nolaw += 1
            continue
        A, B = ps[0]
        always, fr = fronts(r["code"], A, B, 1600, marks)
        res.append((r["code"], always, fr))
    stay = [z for z in res if z[1]]
    fr = np.array([z[2] for z in stay], dtype=float)
    m2["rules_with_127_words"] = {
        "count": len(top), "without_the_pair_law": nolaw,
        "centre_fits_the_pair_phase_from_tick_400_to_1599": len(stay),
        "front_at_ticks": list(marks),
        "front_min": [int(v) for v in fr.min(axis=0)], "front_median": [float(v) for v in np.median(fr, axis=0)],
        "front_max": [int(v) for v in fr.max(axis=0)],
        "band_never_narrower_between_400_and_1599": int(((marks[2] - fr[:, 2]) > (marks[0] - fr[:, 0])).sum()),
        "front_within_50_cells_of_centre_at_tick_1599": int((fr[:, 2] < 50).sum()),
        "front_speed_histogram_at_tick_1599": {"%.1f-%.1f" % (a, a + 0.1): int(((fr[:, 2] / 1599 >= a) &
                                                                                 (fr[:, 2] / 1599 < a + 0.1)).sum())
                                                for a in np.arange(0, 1.0, 0.1)}}
    out["M2_rule90_on_pairs"] = m2
    out["M3_showcase"] = showcase("021405020", 1, 2, T)
    out["M4_affine_example"] = affine_example("005300500", 4096)
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
