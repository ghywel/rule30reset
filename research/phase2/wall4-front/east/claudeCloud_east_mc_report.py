# claudeCloud, K119: what random easts do beside a centre that alternates for ever.
# Reads the kick words written by claudeCloud_east_mc (S bits per sample) and reports
#   fates       the period of the tail (second half of the run), if any, and the tail word
#   trap        for the rest: where the last gap other than 3 or 5 ends; the 3/5 gap sequence after that
#               (and after white tick 300): block entropies, the commonest block of each length
#   signature  the same early test as claudeCloud_east_seed.c: period 2, 5, 7 or 18 on white ticks 60..149
#   atoms       the longest kick-word prefix shared by two samples whose tails are not periodic, and the
#               longest stretch shared from white tick 1000 on
# usage: python3 claudeCloud_east_mc_report.py S out.json file [file ...]
import sys, json, math, collections
import numpy as np

S = int(sys.argv[1]); out = sys.argv[2]; files = sys.argv[3:]
B = (S + 7) // 8
HALF = S // 2
MAXP = 64
KMAX = 24

sig = collections.Counter()
fates = collections.Counter(); tail_words = collections.Counter(); periodic_from = collections.defaultdict(list)
last_odd = []; open_rows = []; gap_counts = collections.Counter()
codes = {k: [] for k in range(1, KMAX + 1)}
n_total = 0; n_gaps = 0; not_trapped = 0

for path in files:
    raw = np.fromfile(path, dtype=np.uint8)
    n = raw.size // B
    raw = raw[: n * B].reshape(n, B)
    for a in range(0, n, 20000):
        k = np.unpackbits(raw[a:a + 20000], axis=1, bitorder='little')[:, :S]
        m = k.shape[0]; n_total += m
        early = k[:, 60:150]; has = early.any(axis=1); done = np.zeros(m, dtype=bool)
        for name, p in (("period2", 2), ("period5", 5), ("period7", 7), ("period18", 18)):
            ok = has & ~done & np.all(early[:, :-p] == early[:, p:], axis=1)
            sig[name] += int(ok.sum()); done |= ok
        sig["none"] += int((~done).sum())
        per = np.zeros(m, dtype=np.int32)
        tail = k[:, HALF:]
        for p in range(1, MAXP + 1):
            ok = (per == 0) & np.all(tail[:, :-p] == tail[:, p:], axis=1)
            per[ok] = p
        for i in range(m):
            row = k[i]
            if per[i]:
                p = int(per[i])
                w = ''.join(map(str, row[S - 2 * p: S - p]))
                w = min(w[r:] + w[:r] for r in range(p))
                fates["period %d" % p] += 1; tail_words[w] += 1
                lo = HALF
                while lo > 0 and row[lo - 1] == row[lo - 1 + p]: lo -= 1
                periodic_from[w].append(lo)
                continue
            fates["not periodic"] += 1
            open_rows.append(np.packbits(row, bitorder='big').tobytes())
            pos = np.flatnonzero(row)
            gaps = np.diff(pos)
            odd = np.flatnonzero((gaps != 3) & (gaps != 5))
            lo = int(pos[odd[-1] + 1]) if odd.size else 0
            last_odd.append(lo)
            start = max(lo, 300)
            g = gaps[pos[:-1] >= start]
            if g.size == 0 or lo > S - 600:
                not_trapped += 1; continue
            for v, c in zip(*np.unique(g, return_counts=True)): gap_counts[int(v)] += int(c)
            bits = (g == 3).astype(np.uint32)
            n_gaps += bits.size
            for kk in range(1, KMAX + 1):
                if bits.size < kk: break
                win = np.lib.stride_tricks.sliding_window_view(bits, kk)
                codes[kk].append((win << np.arange(kk, dtype=np.uint32)).sum(axis=1, dtype=np.uint32))

res = {"S": S, "samples": n_total, "signature_60_150": dict(sig), "fates": dict(fates), "tail_words": dict(tail_words.most_common(12)),
       "periodic_from": {w: {"median": int(np.median(v)), "max": int(max(v)), "n": len(v)} for w, v in periodic_from.items()}}
lo = np.array(last_odd)
res["not_periodic"] = {"n": int(lo.size), "last_gap_not_3_or_5_ends_by": {str(q): int(np.quantile(lo, q)) for q in (0.5, 0.9, 0.99, 0.999, 1.0)},
                       "still_outside_trap_at_end": int(not_trapped), "gaps_in_trap": dict(sorted(gap_counts.items())), "trap_gaps": int(n_gaps)}
blocks = []; prevH = 0.0
for kk in range(1, KMAX + 1):
    if not codes[kk]: break
    c = np.bincount(np.concatenate(codes[kk]), minlength=1 << kk).astype(np.float64)
    tot = c.sum(); nz = c[c > 0]
    H = float(-(nz / tot * np.log2(nz / tot)).sum())
    top = int(np.argmax(c))
    blocks.append({"k": kk, "words": int(nz.size), "H": round(H, 5), "increment": round(H - prevH, 5),
                   "top": ''.join('3' if (top >> j) & 1 else '5' for j in range(kk)), "top_share": float(c[top] / tot),
                   "min_entropy_per_gap": round(-math.log2(c[top] / tot) / kk, 5)})
    prevH = H
res["blocks"] = blocks

def lcp(a, b):
    n = min(len(a), len(b)); i = 0
    while i < n and a[i] == b[i]: i += 1
    if i == n: return 8 * n
    x = a[i] ^ b[i]; return 8 * i + (8 - x.bit_length())
open_rows.sort()
l1 = sorted(lcp(open_rows[i], open_rows[i + 1]) for i in range(len(open_rows) - 1))
suf = sorted(r[1000 // 8:] for r in open_rows)
l2 = sorted(lcp(suf[i], suf[i + 1]) for i in range(len(suf) - 1))
res["shared"] = {"longest_shared_prefix_white_ticks": l1[-5:], "identical_pairs": int(sum(1 for v in l1 if v >= S - 7)),
                 "longest_shared_from_tick_1000": l2[-5:]}
json.dump(res, open(out, "w"), indent=1)
print(json.dumps({k: res[k] for k in ("samples", "signature_60_150", "fates", "tail_words", "periodic_from", "not_periodic", "shared")}, indent=1))
for b in blocks: print(b)
