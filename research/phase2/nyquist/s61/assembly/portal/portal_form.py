"""claudeM5 (S61 assembly): derive the portal source Rule30Submission.lean from the kit form, for the verifier's kit 5fb5915.

usage: python3 -I portal_form.py KIT_LEAN_DIR REACH PIN_LEAN_DIR > Rule30Submission.lean
KIT_LEAN_DIR is the lean/ directory of a checkout at the S61 kit commit. REACH lists the declarations the headlines
reach (reach_all.txt, written by reach.lean), and PIN_LEAN_DIR that of the verifier's kit. The declarations reached
that the verifier's kit lacks are carried byte for byte in source order, in nested namespaces of the same names, each with the opens
its declarations need. Rule30LagTwoStrips is carried whole.
"""
import os, re, sys, collections
K = sys.argv[1] + '/Ruliology/CellularAutomata/'
PIN = sys.argv[3] + '/Ruliology/CellularAutomata/'
CARRY = [  # module, what, opens
 ('Rule30AntitheticGreenAndTauberian', 'spins and alternating signs, and the one-ray identity (G.P.J.W. Quint)',
  'open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen\n'
  'open Ruliology.CellularAutomata.Rule30Realization (evol)'),
 ('Rule30SourceObservables', 'the indicator of a colour', ''),
 ('Rule30RootedWhiteReturns', 'a clock some wheel never takes up',
  'open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals\n'
  'open Ruliology.CellularAutomata.Rule30LeftUnbounded (code code_lt code_inj pigeonhole)'),
 ('Rule30LeftAntiPeriod', 'the law after a white diagonal, for any recurrence', ''),
 ('Rule30WesternCut', 'cuts at doublings, their clocks and periodic weights', 'KIT'),
]
GEN = re.compile(r'\.(match_\d+|eq_\d+|eq_def|proof_\d+|rec|casesOn|mk|noConfusion|ctorIdx|recOn|below|brecOn|congr_simp|induct)(\b|_)|\._')
reach = collections.defaultdict(set)
for l in open(sys.argv[2]):
    m, n = l.split()
    m = m.replace('Ruliology.CellularAutomata.', ''); n = n.replace('Ruliology.CellularAutomata.', '')
    if not GEN.search(n): reach[m].add(n[len(m) + 1:])
HEAD = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|def|abbrev|structure|inductive) ([^\s:({\[]+)")


def kit_opens(mod, carried):
    """the module's own top-level opens, each explicit list cut to the names the portal source has"""
    src = open(K + mod + '.lean').read()
    body = src[src.index('namespace Ruliology.CellularAutomata.' + mod):]
    body = body[:body.index('\n/-!')]
    lines = re.findall(r'(?ms)^open [^\n]*(?:\n  [^\n]*)*', body)
    out = []
    for l in lines:
        l = ' '.join(l.split())
        m = re.match(r'open (\S+) \((.*)\)$', l)
        if not m: out.append(l); continue
        ns, names = m.group(1), m.group(2).split()
        pin = PIN + ns + '.lean'
        have = carried.get(ns, set()) | ({h.group(1) for h in HEAD.finditer(open(pin).read())} if os.path.exists(pin) else set())
        keep = [n for n in names if n in have]
        if keep: out.append(f'open {ns} (' + ' '.join(keep) + ')')
    return '\n'.join(out)


CARRIED = {}


def carry(mod, opens):
    s = open(K + mod + '.lean').read()
    pin = open(PIN + mod + '.lean').read() if os.path.exists(PIN + mod + '.lean') else ''
    have = {m.group(1) for m in HEAD.finditer(pin)}
    want = set(reach[mod]) - have; out = []
    CARRIED[mod] = set(want)
    if opens == 'KIT': opens = kit_opens(mod, CARRIED)
    heads = list(HEAD.finditer(s))
    for k, m in enumerate(heads):
        if m.group(1) not in want: continue
        i = m.start()
        if s[:i].endswith('-/\n'): i = s.rindex('/--', 0, i)
        e = s.find('\n\n', m.start()); e = e if e > 0 else len(s)
        if k + 1 < len(heads):
            n = heads[k + 1].start()
            if s[:n].endswith('-/\n'): n = s.rindex('/--', 0, n)
            e = min(e, n)
        out.append(s[i:e].rstrip()); want.discard(m.group(1))
    assert not want, (mod, want)
    head = f'namespace {mod}' + ('\n' + opens if opens else '')
    return f'{head}\n\n' + '\n\n'.join(out) + f'\n\nend {mod}'


def whole(mod):
    s = open(K + mod + '.lean').read()
    s = s[s.index('/-!'):]
    return s.replace('\n@[expose] public section\n', '').replace('namespace Ruliology.CellularAutomata.', 'namespace ') \
        .replace('end Ruliology.CellularAutomata.', 'end ').rstrip()


parts = [f"/-! ### Carried from the kit, newer than the verifier's commit: {what}, from {mod} -/\n\n{carry(mod, op)}"
         for mod, what, op in CARRY]
out = f'''import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30P2Bridge
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization (evol)

{chr(10).join(p + chr(10) for p in parts)}
{whole('Rule30LagTwoStrips')}

end Rule30Submission
'''
sys.stdout.write(out)
print('quotes', out.count('"'), 'backslashes', out.count('\\'), 'bytes', len(out.encode()), file=sys.stderr)
