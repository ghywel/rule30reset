# claudeCloud, K119: read the counts printed by kick_law and report the exact law of the kick word.
# usage: python3 claudeCloud_kick_law_report.py M file_white_onset file_black_onset [out.json]
import sys, json, math
from fractions import Fraction
from collections import defaultdict

def load(path, M):
    cnt = defaultdict(int)
    for line in open(path):
        w, c = line.split(); cnt[int(w)] += int(c)
    assert sum(cnt.values()) == 1 << (2 * M), (path, sum(cnt.values()))
    return cnt

def word(w, m): return ''.join('1' if (w >> i) & 1 else '0' for i in range(m))

def marginals(cnt, M):
    """pi[m][word string] = count out of 4^M, for every prefix length m."""
    pi = [None] * (M + 1)
    pi[M] = {word(w, M): c for w, c in cnt.items()}
    for m in range(M - 1, -1, -1):
        d = defaultdict(int)
        for s, c in pi[m + 1].items(): d[s[:m]] += c
        pi[m] = dict(d)
    return pi

def report(cnt, M, name):
    tot = 1 << (2 * M)
    pi = marginals(cnt, M)
    out = {"onset": name, "M": M, "by_length": []}
    lang = [set(pi[m]) for m in range(M + 1)]
    # minimal forbidden words: factors (anywhere) of words that occur are "allowed"; a word is minimal forbidden
    # as a PREFIX word if it does not occur though both its longest proper prefix and ... (prefix language only).
    factors = set()
    for s in pi[M]:
        for i in range(M):
            for j in range(i + 1, M + 1): factors.add(s[i:j])
    minimal = []
    for L in range(1, M + 1):
        for v in range(1 << L):
            s = format(v, '0%db' % L)
            if s in factors: continue
            if s[1:] in factors and s[:-1] in factors: minimal.append(s)
    out["factor_language_size"] = [sum(1 for f in factors if len(f) == L) for L in range(1, M + 1)]
    out["minimal_forbidden_factors"] = minimal
    for m in range(1, M + 1):
        p = pi[m]
        probs = sorted(p.values(), reverse=True)
        H = -sum(c / tot * math.log2(c / tot) for c in probs)
        top = max(p, key=p.get)
        pk = sum(c for s, c in p.items() if s[-1] == '1')
        # conditional chance of a kick at tick m given the history, over histories that do not end in a kick
        conds = []
        for s, c in pi[m - 1].items():
            if s and s[-1] == '1': continue
            k = p.get(s + '1', 0)
            conds.append((Fraction(k, c), s))
        lo = min(conds); hi = max(conds)
        out["by_length"].append({
            "m": m, "words": len(p), "entropy_bits": round(H, 6), "top_word": top,
            "top_prob": str(Fraction(p[top], tot)), "top_prob_float": p[top] / tot,
            "kick_prob": str(Fraction(pk, tot)), "kick_prob_float": pk / tot,
            "cond_kick_min": [str(lo[0]), lo[1]], "cond_kick_max": [str(hi[0]), hi[1]],
            "forced_histories": sum(1 for f, s in conds if f == 0 or f == 1), "histories": len(conds)})
    return out

if __name__ == "__main__":
    M = int(sys.argv[1])
    res = [report(load(sys.argv[2], M), M, "white"), report(load(sys.argv[3], M), M, "black")]
    for r in res:
        print("onset", r["onset"], "M", M)
        print("  factor language sizes by length:", r["factor_language_size"])
        print("  minimal forbidden factors:", r["minimal_forbidden_factors"])
        for b in r["by_length"]:
            print("  m=%2d words=%4d H=%.4f kick=%-12s top=%s %.6f  cond kick min %s after %s, max %s after %s; forced %d of %d" % (
                b["m"], b["words"], b["entropy_bits"], b["kick_prob"], b["top_word"], b["top_prob_float"],
                b["cond_kick_min"][0], b["cond_kick_min"][1] or "-", b["cond_kick_max"][0], b["cond_kick_max"][1] or "-",
                b["forced_histories"], b["histories"]))
    if len(sys.argv) > 4: json.dump(res, open(sys.argv[4], "w"), indent=1)
