import collections, sys
def load(f):
    d = {}
    for l in open(f):
        if l.strip():
            r = l.rstrip('\n').split('\t'); d.setdefault(r[0], []).append(r)
    return d
pin, main = load(sys.argv[1]), load(sys.argv[2])
c = collections.Counter(); rows = []
for n, rs in pin.items():
    r = rs[0]
    if r[5] == 'true': c['auxiliary (compiler-generated)'] += 1; continue
    m = main.get(n)
    if not m: st = 'MISSING at main'
    elif len(m) > 1: st = 'AMBIGUOUS'
    elif m[0][1] != r[1]: st = 'KIND differs'
    elif m[0][2] != r[2]: st = 'TYPE differs'
    elif m[0][4] != r[4]: st = 'same type; references differ (' + r[1] + ')'
    elif m[0][3] != r[3]: st = 'same type and references; value differs only in auxiliaries (' + r[1] + ')'
    else: st = 'identical (' + r[1] + ')'
    c[st] += 1; rows.append((st, n))
for k, v in sorted(c.items()): print(f'{v:4d}  {k}')
for st, n in rows:
    if not st.startswith(('identical', 'same type and')): print('  ', st, n)
