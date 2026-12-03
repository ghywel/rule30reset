# claudeCloud, K120: questions asked AFTER the registered runs (not registered, not predictions).
# Reads the kick words written by claudeCloud_east_mc (run B) and reports
#   runs      in the trap, the number of 5-gaps between two successive 3-gaps: its law, the chance of a 3-gap
#             after j 5-gaps, and whether successive runs are independent
#   rare      how often 33, 353 and 3553 occur (prediction B4 said never), and how many gaps after the last gap
#             other than 3 or 5 they sit (the kit excludes 3553 and, but for a first gap, 33 after trap entry)
#   outside   how long an east stays outside the trap: the share still outside at white tick x
#   atoms     among easts whose tail is periodic: the commonest whole kick words (the largest atoms seen)
# usage: python3 claudeCloud_east_posthoc.py S out.json file [file ...]
import sys, json, math, collections
import numpy as np

S = int(sys.argv[1]); out = sys.argv[2]; files = sys.argv[3:]
B = (S + 7) // 8; HALF = S // 2; MAXP = 64
runs = collections.Counter(); pairs = collections.Counter(); rare = collections.Counter(); ngaps = 0
after = collections.Counter(); after3 = collections.Counter()
last_odd = []; whole = collections.Counter(); n_total = 0; n_per = 0; tails = collections.Counter()
where = {"33": [0, 0, 0], "3553": [0, 0, 0], "353": [0, 0, 0]}

for path in files:
    raw = np.fromfile(path, dtype=np.uint8); n = raw.size // B; raw = raw[: n * B].reshape(n, B)
    for a in range(0, n, 20000):
        k = np.unpackbits(raw[a:a + 20000], axis=1, bitorder='little')[:, :S]
        m = k.shape[0]; n_total += m
        per = np.zeros(m, dtype=np.int32); tail = k[:, HALF:]
        for p in range(1, MAXP + 1):
            ok = (per == 0) & np.all(tail[:, :-p] == tail[:, p:], axis=1); per[ok] = p
        for i in range(m):
            row = k[i]
            if per[i]:
                n_per += 1; p = int(per[i])
                w = ''.join(map(str, row[S - 2 * p: S - p])); w = min(w[r:] + w[:r] for r in range(p))
                tails[w] += 1; whole[(w, np.packbits(row).tobytes())] += 1
                continue
            pos = np.flatnonzero(row); gaps = np.diff(pos)
            odd = np.flatnonzero((gaps != 3) & (gaps != 5))
            lo = int(pos[odd[-1] + 1]) if odd.size else 0
            last_odd.append(lo)
            start = max(lo, 300)
            g = gaps[pos[:-1] >= start]
            if g.size == 0 or lo > S - 600: continue
            ngaps += g.size
            # where the rare words sit: gap index counted from the last gap other than 3 or 5 (whole tail, not from tick 300)
            first = int(odd[-1]) + 1 if odd.size else 0
            h = gaps[first:]
            for wd, idx in (("33", np.flatnonzero((h[:-1] == 3) & (h[1:] == 3))),
                            ("3553", np.flatnonzero((h[:-3] == 3) & (h[1:-2] == 5) & (h[2:-1] == 5) & (h[3:] == 3))),
                            ("353", np.flatnonzero((h[:-2] == 3) & (h[1:-1] == 5) & (h[2:] == 3)))):
                if idx.size:
                    where[wd][0] += int(idx.size); where[wd][1] = max(where[wd][1], int(idx.max())); where[wd][2] += int((idx > 48).sum())
            rare["33"] += int(np.count_nonzero((g[:-1] == 3) & (g[1:] == 3)))
            rare["353"] += int(np.count_nonzero((g[:-2] == 3) & (g[1:-1] == 5) & (g[2:] == 3)))
            rare["3553"] += int(np.count_nonzero((g[:-3] == 3) & (g[1:-2] == 5) & (g[2:-1] == 5) & (g[3:] == 3)))
            three = np.flatnonzero(g == 3)
            r = np.diff(three) - 1                       # 5-gaps between successive 3-gaps
            for v, c in zip(*np.unique(np.minimum(r, 60), return_counts=True)): runs[int(v)] += int(c)
            if r.size > 1:
                q = np.minimum(r, 12)
                for v, c in zip(*np.unique(q[:-1] * 13 + q[1:], return_counts=True)): pairs[int(v)] += int(c)
            # the chance of a 3-gap after exactly j 5-gaps since the last 3-gap (j counted from a seen 3-gap)
            if three.size:
                idx = np.arange(g.size)
                last3 = np.maximum.accumulate(np.where(g == 3, idx, -1))
                prev3 = np.concatenate(([-1], last3[:-1]))        # the last 3-gap strictly before this gap
                seen = prev3 >= 0
                j = np.minimum((idx - prev3 - 1)[seen], 60); is3 = (g[seen] == 3)
                for v, c in zip(*np.unique(j, return_counts=True)): after[int(v)] += int(c)
                for v, c in zip(*np.unique(j[is3], return_counts=True)): after3[int(v)] += int(c)

res = {"S": S, "samples": n_total, "trap_gaps": ngaps}
tot = sum(runs.values()); mean = sum(v * c for v, c in runs.items()) / tot
H = -sum(c / tot * math.log2(c / tot) for c in runs.values())
res["runs_of_5_between_3s"] = {"runs": tot, "mean": round(mean, 5), "entropy_bits": round(H, 5),
    "renewal_entropy_per_gap": round(H / (mean + 1), 5),
    "law": {str(v): round(runs[v] / tot, 6) for v in sorted(runs) if runs[v] / tot >= 5e-5 or v < 8}}
res["chance_of_3_after_j_fives"] = {str(j): [after3[j], after[j], round(after3[j] / after[j], 5)] for j in sorted(after) if after[j] >= 2000}
# are successive runs independent?  mutual information of (run, next run), runs capped at 12
tp = sum(pairs.values()); pa = collections.Counter(); pb = collections.Counter()
for v, c in pairs.items(): pa[v // 13] += c; pb[v % 13] += c
mi = sum(c / tp * math.log2((c / tp) / (pa[v // 13] / tp * pb[v % 13] / tp)) for v, c in pairs.items())
res["successive_runs"] = {"pairs": tp, "mutual_information_bits": round(mi, 6),
    "next_run_is_3_given_run": {str(a): round(pairs[a * 13 + 3] / pa[a], 5) for a in sorted(pa) if pa[a] >= 5000}}
res["rare"] = {wd: [rare[wd], round(rare[wd] / ngaps, 8)] for wd in ("33", "353", "3553")}
res["rare_position_from_last_other_gap"] = {wd: {"count": v[0], "largest_gap_index": v[1], "beyond_gap_48": v[2]} for wd, v in where.items()}
lo = np.array(last_odd)
res["still_outside_the_trap_at_white_tick"] = {str(x): [int((lo > x).sum()), round(float((lo > x).mean()), 6)] for x in (10, 50, 100, 200, 400, 600, 800, 1000, 1200, 1400, 1600, 1800, 2000)}
top = whole.most_common(8)
res["periodic"] = {"samples": n_per, "tails": dict(tails.most_common()), "distinct_whole_words": len(whole),
    "commonest_whole_words": [{"tail": w, "count": c, "share_of_all": round(c / n_total, 6),
        "starts": ''.join(map(str, np.unpackbits(np.frombuffer(b, dtype=np.uint8))[:40]))} for (w, b), c in top]}
json.dump(res, open(out, "w"), indent=1)
print(json.dumps(res, indent=1))
