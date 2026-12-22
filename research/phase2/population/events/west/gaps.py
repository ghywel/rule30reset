"""Fresh forbidden windows beside an alternating centre, against the kit's GE2 gap language.

Beside an alternating centre the white ticks read a (white west) or b (black west).  The kit's
Rule30PeriodTwoWidth13 shows that late traces keep the a's 2, 3, 4 or 5 white ticks apart, with
consecutive gaps in 22 24 25 33 35 45 52 53 55 (GE2).  Here a window is forbidden when it
contains one of the minimal forbidden windows (argument 1).  Prints the single gaps, the pairs,
two GE2 words that are forbidden, and growth rates per white tick of the three languages."""
import sys
from collections import deque
words = open(sys.argv[1]).read().split()
wset = set(words)
def forbidden(s):
    return any(s[i:j] in wset for i in range(len(s)) for j in range(i + 1, len(s) + 1))
alt = lambda whites: 'B'.join(whites)
PAIRS = {(2, 2), (2, 4), (2, 5), (3, 3), (3, 5), (4, 5), (5, 2), (5, 3), (5, 5)}
print('single gaps (a, then g-1 b, then a):')
for g in range(1, 8):
    print(f'  gap {g}: {"forbidden" if forbidden(alt("a" + "b" * (g - 1) + "a")) else "allowed"}')
for k in (4, 5):
    print(f'  {k} b in a row: {"forbidden" if forbidden(alt("b" * k)) else "allowed"}')
print('gap pairs with both gaps in 2..5:')
for g1 in range(2, 6):
    for g2 in range(2, 6):
        s = alt('a' + 'b' * (g1 - 1) + 'a' + 'b' * (g2 - 1) + 'a')
        ge2 = 'allowed' if (g1, g2) in PAIRS else 'excluded'
        print(f'  {g1}{g2}: GE2 {ge2:8s} fresh window {"forbidden" if forbidden(s) else "allowed"}')
for s in ('bBaBbBaBbBaBbBbBbBbBa', 'bBbBaBbBaBbBaBbBbBbBb'):
    hit = min((s[i:j] for i in range(len(s)) for j in range(i + 1, len(s) + 1) if s[i:j] in wset),
              key=len)
    print(f'GE2 factor of the gap cycle 2,2,5: {s} contains {hit}')

# growth rates per white tick, by power iteration over product automata
class AC:
    def __init__(self, pats):
        self.go = [{}]; self.out = [False]; fail = [0]
        for p in pats:
            v = 0
            for ch in p:
                if ch not in self.go[v]:
                    self.go[v][ch] = len(self.go); self.go.append({}); self.out.append(False)
                    fail.append(0)
                v = self.go[v][ch]
            self.out[v] = True
        q = deque()
        for ch, u in self.go[0].items(): q.append(u)
        self.trans = {}
        while q:
            v = q.popleft()
            for ch, u in self.go[v].items():
                f = fail[v]
                while f and ch not in self.go[f]: f = fail[f]
                fail[u] = self.go[f].get(ch, 0) if self.go[f].get(ch, 0) != u else 0
                self.out[u] = self.out[u] or self.out[fail[u]]
                q.append(u)
        self.fail = fail
    def step(self, v, ch):
        while v and ch not in self.go[v]: v = self.fail[v]
        return self.go[v].get(ch, 0)
ac = AC([w for w in words if set(w) <= set('Bab')])
def ge2_step(state, ch):
    last, run = state
    if ch == 'b':
        return (last, run + 1) if run + 1 <= 4 else None
    g = run + 1
    if run == -1: return (0, 0)          # first a seen
    if g < 2 or g > 5: return None
    if last and (last, g) not in PAIRS: return None
    return (g, 0)
def growth(use_ge2, use_fresh, n=600):
    start = ((0, -1) if use_ge2 else None, 0)
    cur = {start: 1.0}; rate = 0.0
    for i in range(n):
        nxt = {}
        for (gs, v), c in cur.items():
            for ch in 'ab':
                g2 = ge2_step(gs, ch) if use_ge2 else None
                if use_ge2 and g2 is None: continue
                if gs and gs[1] == -1 and ch == 'b': g2 = gs  # before the first a: free run
                v2 = v
                if use_fresh:
                    v2 = ac.step(v, ch)
                    if ac.out[v2]: continue
                    v2 = ac.step(v2, 'B')
                    if ac.out[v2]: continue
                key = (g2, v2)
                nxt[key] = nxt.get(key, 0.0) + c
        tot = sum(nxt.values()); rate = tot
        cur = {k: c / tot for k, c in nxt.items()}
    return rate, len(cur)
for name, a, b in (('GE2 alone', True, False), ('fresh windows alone', False, True),
                   ('GE2 and fresh windows', True, True)):
    r, states = growth(a, b)
    print(f'growth per white tick, {name}: {r:.6f} ({states} live states)')
