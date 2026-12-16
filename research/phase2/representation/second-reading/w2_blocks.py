# claudeM5: the white-run law under an alternating centre (black at even ticks), with free fresh runs.
# Checks the A/B/C/D block code, the kicks, and the one-phase ambiguity examples.
import itertools, random
def run(lams):
    """Drive the law from a black tick with l = 0. Returns per-tick (c, l)."""
    out = []; l = 0; t = 0; it = iter(lams)
    while True:
        c = 1 if t % 2 == 0 else 0
        out.append((c, l))
        if c == 0: l = max(l - 1, 0)
        elif l >= 2: l = 0
        elif l == 1: l = 1
        else:
            try: l = next(it)
            except StopIteration: return out
        t += 1
def blocks(lams):
    return ''.join('A' if x == 1 else 'B' if x == 2 else 'C' if x % 2 else 'D' for x in lams)
code_p = {'A': '01', 'B': '0011', 'C': '0100', 'D': '0010'}
code_kick = {'A': '0', 'B': '00', 'C': '01', 'D': '01'}
code_pw = {'A': '1', 'B': '01', 'C': '10', 'D': '00'}
code_pb = {'A': '0', 'B': '01', 'C': '00', 'D': '01'}
random.seed(30); bad = 0
for trial in range(2000):
    lams = [random.choice([1, 1, 2, 3, 4, 5, 6, 7]) for _ in range(30)]
    ticks = run(lams)[:-1]          # drop the final black tick that waits for a fresh run
    p = ''.join(str(l % 2) for c, l in ticks)
    kicks = ''.join(str(int(l == 0)) for c, l in ticks if c == 0)
    pw = ''.join(str(l % 2) for c, l in ticks if c == 0)
    pb = ''.join(str(l % 2) for c, l in ticks if c == 1)
    b = blocks(lams)
    exp = [''.join(code[x] for x in b) for code in (code_p, code_kick, code_pw, code_pb)]
    bad += [p, kicks, pw, pb] != exp
print('block codes on 2000 random fresh-run sequences:', 'ok' if bad == 0 else f'{bad} failures')
# Both phases together decode the blocks (prefix decoding with lookahead): check unique parse of p.
def parses(s, code, limit=10):
    res = []
    def go(i, acc):
        if len(res) > limit: return
        if i == len(s): res.append(acc); return
        for k, w in code.items():
            if s.startswith(w, i): go(i + len(w), acc + k)
    go(0, ''); return res
amb = 0
for n in range(1, 9):
    for w in itertools.product('ABCD', repeat=n):
        s = ''.join(code_p[x] for x in w)
        # C and D share p but differ only in lambda's parity class; they are distinct in p ('0100' vs '0010')
        if len(set(parses(s, code_p))) > 1: amb += 1
print('both phases: block words up to length 8 with an ambiguous parse of p:', amb)
s = '100100' * 3
print('white phase (100)^3 parses:', sorted(set(parses(s, code_pw, 100)))[:6], '...')
print('  kicks of ADADADADADAD:', ''.join(code_kick[x] for x in 'ADADADADADAD'), ' kicks of CBDCBDCBD:', ''.join(code_kick[x] for x in 'CBDCBDCBD'))
s = '0' * 6
print('black phase 0^6 parses:', sorted(set(parses(s, code_pb, 100))))
