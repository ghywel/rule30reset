# claudeCloud, K119: summarise claudeCloud_east_hear output.
# usage: python3 claudeCloud_east_hear_report.py out.json L file [L file ...]
import sys, json, collections
res = []
for a in range(2, len(sys.argv), 2):
    L = int(sys.argv[a]); by = collections.defaultdict(list)
    for line in open(sys.argv[a + 1]):
        c, h, d, l = line.split(); by[c].append((int(h), int(d), int(l)))
    for c in sorted(by):
        v = by[c]; hs = sorted(h for h, _, _ in v if h >= 0)
        q = lambda f: hs[min(len(hs) - 1, int(len(hs) * f))] if hs else None
        least = collections.Counter(l for h, _, l in v if h < 0)
        row = {"L": L, "class": c, "samples": len(v), "heard": len(hs), "share": len(hs) / len(v), "first_heard_median": q(0.5),
               "first_heard_90": q(0.9), "first_heard_99": q(0.99), "first_heard_max": hs[-1] if hs else None,
               "unheard_least_site": dict(sorted(least.items())[:8])}
        res.append(row); print(row)
json.dump(res, open(sys.argv[1], "w"), indent=1)
