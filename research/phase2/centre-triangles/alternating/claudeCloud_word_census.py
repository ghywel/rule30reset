"""claudeCloud_word_census.py: the two-sided strip test (claudeCloud_alt_strip.c) for every primitive centre word up to
length 8 (ledger K115).  For each word, the least width at which ANY centre position certifies, and the least width at
which the centre at the west end (the one-sided east strip, M233's convention plus one column) certifies.  A width is
tried only while 2^W * len(word) <= NODECAP.  usage: python3 claudeCloud_word_census.py BINARY MAXLEN NODECAP"""
import json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
binary, maxlen, cap = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])

def primitive(n):
    out = []
    for x in range(1 << n):
        w = format(x, '0%db' % n)
        rots = [w[i:] + w[:i] for i in range(n)]
        if w == min(rots) and len(set(rots)) == n:
            out.append(w)
    return out

def run(word, W, A):
    return json.loads(subprocess.run([binary, word, str(W), str(A)], capture_output=True, text=True, check=True).stdout)

def census(word):
    best_any = best_west = None; certA = []; tried = 0
    W = 1
    while (1 << W) * len(word) <= cap and (best_any is None or best_west is None):
        tried = W
        rs = [run(word, W, A) for A in range(W)]
        ok = [r['A'] for r in rs if r['unpinned'] == 0]
        if best_any is None and ok: best_any, certA = W, ok
        if best_west is None and 0 in ok: best_west = W
        W += 1
    return dict(word=word, any_position=best_any, positions=certA, west_end=best_west, widths_tried=tried)

words = [w for n in range(1, maxlen + 1) for w in primitive(n)]
with ThreadPoolExecutor(4) as ex:
    for res in ex.map(census, words):
        print(json.dumps(res), flush=True)
