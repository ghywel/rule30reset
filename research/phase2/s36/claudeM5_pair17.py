# claudeM5, S36 research block: which depths D pair with depth 17, i.e. 'D mixed or 17 mixed' under period two,
# using the single-depth scan's graph with both omissions. Usage: claudeM5_pair17.py n  (windows of n symbols).
import sys
sys.argv = [sys.argv[0], sys.argv[1]]
exec(open(sys.argv[0].replace('pair17.py', 'fixed_site_scan.py')).read().split("print('n', n")[0])
res = {}
for D in range(9, Dmax + 1):
    if D == 17: continue
    res[D] = all(rigid_graph(lambda w, a=D, p=p, q=q: not F[w][a][p] and not F[w][17][q]) for p in (0, 1) for q in (0, 1))
print('n', n, 'golden words', len(words), 'depth 17 pairs with:', [D for D in res if res[D]], 'not with:', [D for D in res if not res[D]])
