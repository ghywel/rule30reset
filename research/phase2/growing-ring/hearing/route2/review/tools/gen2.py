"""gen2.py: the tables as Lean."""
import json
def tree(ls):
    if len(ls) == 1 and ls[0][0] == '': return ('%d' if ls[0][1] == 'E' else '-%d') % ls[0][2]
    a = [(p[1:], k, v) for p, k, v in ls if p[0] == '0']; b = [(p[1:], k, v) for p, k, v in ls if p[0] == '1']
    q = lambda s: '(%s)' % s if ' ' in s or s[0] == '-' else s
    return '.node %s %s' % (q(tree(a)), q(tree(b)))
def wrap(items, ind='    ', width=112):
    lines = []; cur = ind
    for i, x in enumerate(items):
        t = x+(',' if i < len(items)-1 else '')
        if len(cur)+len(t) > width: lines.append(cur); cur = ind
        cur += t
    return '\n'.join(lines+[cur])
out = []
info = [('white', 'White.'), ('checker', 'The checkerboard.'), ('four', 'The row 1000, which repeats after 8 ticks.'),
  ('five', 'The row 11100, which repeats after 5 ticks.'), ('eight', 'The row 11100000, which repeats after 40 ticks.'),
  ('nine', 'The row 111000000, which repeats after 72 ticks.'), ('ten', 'The row 1011100000, which repeats after 15 ticks.'),
  ('twelve', 'The row 100111110000, which repeats after 3 ticks.'), ('fourteen', 'The pattern of 28 cells that repeats after 14 ticks.')]
for name, doc in info:
    d = json.load(open('tab/%s.json' % name))
    items = [tree([tuple(x) for x in d['T'][str(k)]]) for k in range(d['N'])]
    out.append('''/-- %s -/
def %s : Wheel where
  size := %d
  word := %d
  west := %d
  tick := %d
  unit := %d
  lead := %d
  table := [
%s]
''' % (doc, name, d['N'], d['word'], d['west'], d['tick'], d['unit'], d['lead'], wrap(items)))
print('\n'.join(out))
