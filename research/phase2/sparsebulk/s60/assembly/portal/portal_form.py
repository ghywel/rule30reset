"""claudeM5 (S60 assembly): derive the portal source Rule30Submission.lean from the kit form, for the verifier's kit 5fb5915.

usage: python3 -I portal_form.py KIT_LEAN_DIR REACH > Rule30Submission.lean
KIT_LEAN_DIR is the lean/ directory of a checkout at the S60 kit commit. REACH lists the declarations the headlines
reach (reach.txt). The verifier's kit lacks the modules in CARRY. The declarations reached in them are carried byte for
byte, in nested namespaces of the same names. The three S60 modules are carried whole.
"""
import re, sys, collections
K = sys.argv[1] + '/Ruliology/CellularAutomata/'
CARRY = [  # module, whose, scaffolding opened before its declarations
 ('Rule30DrivenRightCode', 'the driven right half (Katip Kurtuluş)', ''),
 ('Rule30AlternatingArrivals', 'the alternating centre', ''),
 ('Rule30CoincidentForks', 'the rule for a whole history (bair82)', ''),
 ('Rule30WesternReferences', 'the western prefix and the gate', 'open Rule30CoincidentForks'),
 ('Rule30WesternForkBudget', 'counting words (Tigran Nersissian)', ''),
 ('Rule30WesternGrowthBudget', 'the late western words (Tigran Nersissian)', 'open Rule30WesternForkBudget Rule30WesternReferences\nopen Rule30WesternReferences.Recurrent (west)'),
 ('Rule30WesternGateBudget', 'the west read from the gate (Tigran Nersissian)',
  'open Rule30WesternForkBudget Rule30WesternGrowthBudget Rule30WesternReferences\nopen Rule30WesternReferences.Recurrent (west)\nopen Rule30AlternatingArrivals (AltCenter)'),
 ('Rule30HorizontalWords', 'the row vocabulary (Dusty Galindo)', None),
 ('Rule30TerminalCensus', 'the terminal census (Dusty Galindo)', 'open Rule30HorizontalDiversity (H row language mem_language)'),
 ('Rule30TerminalHearing', 'pair density', 'open Rule30HorizontalDiversity Rule30TerminalCensus'),
]
CMD = re.compile(r'^(?:/--|/-!|/-|theorem|private|protected|noncomputable|def|abbrev|structure|inductive|end\b|namespace|section|open|local|set_option|@\[|variable|instance|public|import|module|attribute|deriving|--|#)')
reach = collections.defaultdict(set)
for l in open(sys.argv[2]):
    m, n = l.strip().split(' ', 1)
    reach[m.replace('Ruliology.CellularAutomata.', '')].add(n.replace('Ruliology.CellularAutomata.', ''))


def blocks(src):
    """top-level commands with the namespace they stand in"""
    L = src.split('\n'); starts = []; depth = 0
    for i, l in enumerate(L):
        if depth == 0 and CMD.match(l): starts.append(i)
        depth += l.count('/-') - l.count('-/')
    starts.append(len(L)); ns = []; out = []; doc = None
    for a, b in zip(starts, starts[1:]):
        t = '\n'.join(L[a:b]).rstrip()
        if t.startswith('namespace '): ns.append(t.split()[1]); continue
        if re.match(r'(public |noncomputable )*section\b', t) or t.startswith('@[expose] public section'): ns.append(None); continue
        if re.match(r'end\b', t): ns.pop() if ns else None; continue
        if t.startswith('/--') and t.endswith('-/') or t.startswith('/-- ') and '\n' not in t and t.endswith('-/'): doc = t; continue
        if t.startswith('@[') and '\n' not in t and ' def ' not in t and ' theorem ' not in t: doc = (doc + '\n' if doc else '') + t; continue
        full = (doc + '\n' if doc else '') + t; doc = None
        out.append((tuple(x for x in ns if x), full, t))
    return out


NAME = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|def|abbrev|structure|inductive)\s+([^\s:({\[]+)')


def carry(mod):
    top = 'Ruliology.CellularAutomata.'
    out = []; cur = None; pend = []
    want = reach[mod]
    for ns, full, t in blocks(open(K + mod + '.lean').read()):
        path = '.'.join(ns).replace(top, '')
        if t.startswith(('variable', 'open')):
            pend.append((path, full)); continue
        m = NAME.match(t)
        if not m or (path + '.' + m.group(1)) not in want: continue
        if path != cur:
            if cur: out.append(f'end {cur}')
            out.append(f'namespace {path}'); cur = path; given = set()
        for p, v in pend:
            if (p == path or path.startswith(p + '.')) and v not in given:
                given.add(v)
                if v.startswith('variable') and mod == 'Rule30WesternReferences': out.append(v)
        pend = [x for x in pend if x[1].startswith('variable')]
        out.append(full); want.discard(path + '.' + m.group(1))
    out.append(f'end {cur}')
    return '\n\n'.join(out)


def whole(mod):
    s = open(K + mod + '.lean').read()
    s = s[s.index('/-!'):]
    return s.replace('\n@[expose] public section\n', '').replace('\npublic section\n', '').replace('namespace Ruliology.CellularAutomata.', 'namespace ') \
        .replace('end Ruliology.CellularAutomata.', 'end ').rstrip()


parts = []
for mod, what, op in CARRY:
    body = carry(mod)
    if op: body = re.sub(r'(?m)^(namespace \S+)$', lambda m: m.group(1) + '\n' + op + (
        ' Rule30WesternReferences.Recurrent' if m.group(1).endswith('Visibility') else ''), body)
    parts.append(f'/-! ### Carried from the kit, newer than the verifier\'s commit: {what}, from {mod} -/\n\n{body}')
kit = '\n\n'.join(parts)
own = '\n\n'.join(whole(m) for m in ('Rule30GateCover', 'Rule30Certificates/GateCover', 'Rule30WesternGateCount'))
own = own.replace('open Ruliology.CellularAutomata.Rule30GateCover', 'open Rule30GateCover').replace('Ruliology.CellularAutomata.Rule30HorizontalDiversity (', 'Rule30HorizontalDiversity (')
out = f'''import Std
import Ruliology.CellularAutomata.Rule30PeriodTwo
import Ruliology.CellularAutomata.Rule30Realization

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen

{kit}

{own}

end Rule30Submission
'''
sys.stdout.write(out)
left = {m: sorted(x for x in reach[m] if not re.search(r'\.(match_|_|eq_|proof_)|\.(rec|casesOn|mk|noConfusion|ctorIdx|recOn|below|brecOn)\b|\._', x)) for m, _, _ in CARRY}
print({m: v for m, v in left.items() if v}, file=sys.stderr)
print('quotes', out.count('"'), 'backslashes', out.count('\\'), 'bytes', len(out.encode()), file=sys.stderr)
