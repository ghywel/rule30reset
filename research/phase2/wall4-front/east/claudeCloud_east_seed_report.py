# claudeCloud, K119: compare the seed's east (claudeCloud_east_seed) with the exact law of a fair random east.
# usage: python3 claudeCloud_east_seed_report.py seed.json [out.json]
import sys, json, math, itertools
from fractions import Fraction

def kick_word(y, c, m):                     # y: tuple of cells +1.. ; exact, by direct simulation
    y = list(y); out = []
    while len(out) < m:
        if c == 0: out.append(y[0])
        y = [((y[i - 1] if i else c) ^ (y[i] | y[i + 1])) for i in range(len(y) - 1)]
        c ^= 1
    return tuple(out)

def exact_law(c, m):
    n = 2 * m + 1; cnt = {}
    for y in itertools.product((0, 1), repeat=n):
        k = kick_word(y, c, m); cnt[k] = cnt.get(k, 0) + 1
    return {k: Fraction(v, 2 ** n) for k, v in cnt.items()}

r = json.load(open(sys.argv[1]))
out = {"T": r["T"]}
for ci, name in ((0, "white"), (1, "black")):
    pi = {j: exact_law(ci, j) for j in range(1, 6)}
    kick5 = r[name]["kick5"]; n = sum(kick5)
    rows = []; chi = 0.0; zmax = 0.0
    for K in range(32):
        word = tuple((K >> i) & 1 for i in range(5)); p = float(pi[5].get(word, 0))
        if p == 0:
            assert kick5[K] == 0, ("a word no east supplies occurred", name, word)
            continue
        z = (kick5[K] - n * p) / math.sqrt(n * p * (1 - p)); chi += (kick5[K] - n * p) ** 2 / (n * p); zmax = max(zmax, abs(z))
        rows.append({"word": ''.join(map(str, word)), "seed_share": kick5[K] / n, "fair_east": p, "z": round(z, 2)})
    cond = []; zc = 0.0; cells = 0
    match_seen = 0; match_exp = 0.0
    for j in range(1, 6):
        tab = r[name]["joint"][str(j)]
        for D in range(1 << j):
            nD = sum(tab[D])
            if nD == 0: continue
            for K in range(1 << j):
                word = tuple((K >> i) & 1 for i in range(j)); p = float(pi[j].get(word, 0))
                if p == 0:
                    assert tab[D][K] == 0
                    continue
                if nD * p >= 50:
                    z = (tab[D][K] - nD * p) / math.sqrt(nD * p * (1 - p)); zc = max(zc, abs(z)); cells += 1
            dword = tuple((D >> i) & 1 for i in range(j)); pm = float(pi[j].get(dword, 0))
            if j == 5: match_seen += tab[D][D]; match_exp += nD * pm
            cond.append({"j": j, "demand": ''.join(map(str, dword)), "wests": nD, "served": tab[D][D],
                         "served_share": tab[D][D] / nD, "fair_east": pm})
    # First mismatch between supply and demand within five white ticks, west alive (gptIntel, I410: L < Q does not
    # say another east could have served).  Classes: the demand repeats a kick (the kit's check, no east kicks
    # twice running); the demand is otherwise a word no east supplies; the demand is one some east supplies.
    mism = {"double_demand": [0, 0.0], "no_east_can_serve": [0, 0.0], "some_east_can_serve": [0, 0.0]}
    for j in range(1, 6):
        tab = r[name]["joint"][str(j)]
        alive = 0.5 ** ((j - 1) if ci == 0 else j)           # black ticks passed before the j-th white tick
        for D in range(1 << j):
            dword = tuple((D >> i) & 1 for i in range(j))
            kword = dword[:-1] + (1 - dword[-1],)
            K = sum(b << i for i, b in enumerate(kword))
            if j >= 2 and dword[-1] == 1 and dword[-2] == 1: cls = "double_demand"
            elif dword not in pi[j]: cls = "no_east_can_serve"
            else: cls = "some_east_can_serve"
            mism[cls][0] += tab[D][K]
            mism[cls][1] += n * alive * 0.5 ** j * float(pi[j].get(kword, 0))
    out_mism = {k: {"seen": v[0], "fair_row": round(v[1], 1), "z": round((v[0] - v[1]) / math.sqrt(v[1]), 2) if v[1] > 0 else None} for k, v in mism.items()}
    print(name, "first mismatches within five white ticks:", out_mism)
    out[name] = {"onsets": n, "first_mismatch": out_mism, "kick5": rows, "kick5_chi2": round(chi, 2), "kick5_dof": len(rows) - 1, "kick5_max_abs_z": round(zmax, 2),
                 "given_demand_max_abs_z": round(zc, 2), "given_demand_cells": cells, "served": cond,
                 "served_all_five": [match_seen, round(match_exp, 1)]}
    print(name, "onsets", n, "| kick word alone: chi2 %.1f on %d dof, max |z| %.2f | given the demand: max |z| %.2f over %d cells | served through five white ticks: %d seen, %.1f expected"
          % (chi, len(rows) - 1, zmax, zc, cells, match_seen, match_exp))
sg = r["signature"]; out["signature"] = {}
for name in ("white", "black"):
    tot = sum(sg[name]); out["signature"][name] = {k: v / tot for k, v in zip(sg["order"], sg[name])}
    print(name, "signature shares:", {k: round(v / tot, 5) for k, v in zip(sg["order"], sg[name])})
pr = r["pair_return"]; out["pair_return"] = pr
print("pair returns: %d of %d ticks (%.4f; fair row 1/4); with a change %d; certify %.4f of white repeats and %.4f of black repeats (fair row 1/2 each)"
      % (pr["returns"], pr["ticks"], pr["returns"] / pr["ticks"], pr["with_a_change"], pr["with_00"] / pr["repeats_00"], pr["with_11"] / pr["repeats_11"]))
if len(sys.argv) > 2: json.dump(out, open(sys.argv[2], "w"), indent=1)
