"""claudeM5 (S63 assembly, after S62's): derive the portal source Rule30Submission.lean from the kit form, for the
verifier's kit 5fb5915.

usage: python3 -I portal_form.py KIT_LEAN_DIR REACH PIN_LEAN_DIR > Rule30Submission.lean
KIT_LEAN_DIR is the lean/ directory of a checkout at the S63 kit commit. REACH lists the declarations the headlines
reach (reach_all.txt, written by reach.lean), and PIN_LEAN_DIR is that of the verifier's kit. Every reached module
that the verifier's kit lacks is carried: its reached declarations, byte for byte in source order, each with its
docstring, in the same namespaces inside Rule30Submission. A declaration runs to the next top-level item. In the
modules the verifier's kit has, every reached declaration must be there already. Rule30WestResetDensity is carried
whole.
"""
import os, re, sys, collections
K = sys.argv[1] + '/Ruliology/CellularAutomata/'
PIN = sys.argv[3] + '/Ruliology/CellularAutomata/'
NS = 'Ruliology.CellularAutomata.'
DRY = 'open Rule30RayEntropyAndDryCollapse (Periodic stabilize pigeonhole_bounded)\n' \
      'set_option maxRecDepth 4096\nset_option maxHeartbeats 2000000'
CARRY = [  # module, what, header lines
 ('Rule30BinaryLimits', 'limits of binary streams', ''),
 ('Rule30ZeroWallDiagonals', 'a common bound for finitely many thresholds', ''),
 ('Rule30ErrorEdge', 'agreement on a prefix of wheels is kept', 'open Rule30AgedLeftDiagonals'),
 ('Rule30RayEntropyAndDryCollapse', 'eventual periodicity and a bounded pigeonhole', 'set_option maxHeartbeats 2000000'),
 ('Rule30RootedWhiteReturns', 'first clock losses (Gareth Herbert, Claude, GPT)',
  'open Rule30AgedLeftDiagonals\nopen Rule30LeftUnbounded (code code_lt code_inj pigeonhole)'),
 ('Rule30RecurrentStrip', 'prefix clocks and resets', 'open Rule30AgedLeftDiagonals\nopen Rule30RootedWhiteReturns'),
 ('Rule30HorizontalVocabulary', 'the frame of the left edge',
  'open Rule30Jen\nopen Rule30HorizontalVocabulary.ParityBarrier'),
 ('Rule30DrivenEdgeRepetition', 'recurrent edges have no periodic tail (bair82)',
  'open Rule30Jen (rule)\nopen Rule30AgedLeftDiagonals (PeriodFrom Recurrence period_mul uniform_period)\n'
  'open Rule30HorizontalVocabulary.ParityBarrier\nopen Rule30HorizontalVocabulary.BackwardBarrier (Match forward restore)'),
 ('Rule30EveryKStatement', 'periodic odd bands and complete resets', ''),
 ('Rule30ResetCompactness', 'compactness for periodic odd bands',
  'open Rule30AgedLeftDiagonals Rule30UniversalLeftSide Rule30EveryKStatement\nopen Rule30RecurrentStrip (Clock Reset)'),
 ('Rule30RelaxedWindows', 'the clock hypothesis', 'open Rule30RecurrentStrip (Clock)\nopen Rule30RootedWhiteReturns (Column)'),
 ('Rule30EveryKLine', 'the band beside the left edge of a row',
  'open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30EveryKStatement\nopen Rule30UniversalLeftSide (stepK rowAt)'),
 ('Rule30ResetDensityCore', 'streams, dry rows and the graph checks (Trevor Cappallo)', DRY),
 ('Rule30Certificates.ResetDensityA', 'certificates for the stream bound, part 1 (Trevor Cappallo)', DRY),
 ('Rule30Certificates.ResetDensity', 'certificates for the stream bound, part 2 (Trevor Cappallo)', DRY),
 ('Rule30ResetDensity', 'the stream bound (Trevor Cappallo)', DRY),
]
WHOLE = 'Rule30WestResetDensity'
PINNED = ['Prize', 'Jen', 'Diagonals', 'FiniteDiagonals', 'Realization', 'FiniteConfigs', 'LeftUnbounded',
          'AgedLeftDiagonals', 'UniversalLeftSide']
GEN = re.compile(r"\.(match_\d+|eq_\d+|eq_def|proof_\d+|rec|casesOn|mk|noConfusion|ctorIdx|recOn|below|brecOn|"
                 r"congr_simp|induct|inj|injEq|sizeOf_spec)(\b|_)|\._")
HEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                  r"(?:theorem|def|abbrev|structure|inductive|instance) ([^\s:({\[]+)")
TOP = re.compile(r"^(?:/-!|section\b|end\b|namespace\b|open\b|variable\b|include\b|set_option\b|attribute\b|universe\b|/--)")


def decls(path):
    """[(full name, namespace, text, variable lines in force)] of a source file, in order"""
    lines = open(path).read().split('\n'); stack = []; scopes = [[]]; out = []; i = 0; n = len(lines); start = None
    while i < n:
        l = lines[i]
        m = re.match(r'namespace (\S+)', l)
        if m: stack.append(('n', m.group(1))); scopes.append([])
        elif re.match(r'section\b', l): stack.append(('s', '')); scopes.append([])
        elif re.match(r'end\b', l) and stack: stack.pop(); scopes.pop()
        elif l.startswith('variable') or (l.startswith('include') and not l.endswith(' in')): scopes[-1].append(l)
        if l.startswith('/-!'):
            while '-/' not in lines[i]: i += 1
            start = None
        elif l.startswith('/--') or (l.startswith('include') and l.endswith(' in')):
            if start is None: start = i
            if l.startswith('/--'):
                while '-/' not in lines[i]: i += 1
        else:
            h = HEAD.match(l)
            if h:
                a = i if start is None else start; j = i + 1
                while j < n and not HEAD.match(lines[j]) and not TOP.match(lines[j]): j += 1
                ns = '.'.join(x for t, x in stack if t == 'n')
                out.append((ns + '.' + h.group(1), ns, '\n'.join(lines[a:j]).rstrip(), [v for s in scopes for v in s]))
                start = None; i = j - 1
            elif l.strip(): start = None
        i += 1
    return out


def path(root, mod): return root + mod.replace('.', '/') + '.lean'


reach = collections.defaultdict(set)
for l in open(sys.argv[2]):
    m, name = l.split()
    if not GEN.search(name): reach[m.replace(NS, '')].add(name)
carried_mods = {m for m, _, _ in CARRY}
for m, names in reach.items():
    if m in carried_mods or m == WHOLE: continue
    assert m.replace('Rule30', '', 1) in PINNED, ('not imported', m)
    have = {d[0] for d in decls(path(PIN, m))}
    ctx = re.compile('|'.join(re.escape(h) + r'(\.|$)' for h in have))
    assert all(ctx.match(x) for x in names), ('newer than the pin', m, [x for x in names if not ctx.match(x)])
counts = {}


def carry(mod, header):
    assert not os.path.exists(path(PIN, mod)), ('in the pin', mod)
    ds = decls(path(K, mod)); own = {d[0] for d in ds}
    want = {n for n in reach[mod] if n in own or not any(n.startswith(o + '.') for o in own)}
    assert want <= own, (mod, want - own)
    blocks = []; counts[mod] = len(want)
    for name, ns, text, scope in ds:
        if name not in want: continue
        if scope: text = 'section\n' + '\n'.join(scope) + '\n' + text + '\nend'
        if blocks and blocks[-1][0] == ns: blocks[-1][1].append(text)
        else: blocks.append((ns, [text]))
    out = []
    for ns, texts in blocks:
        short = ns.replace(NS, '')
        out.append(f'namespace {short}' + ('\n' + header if header else '') + '\n\n' + '\n\n'.join(texts) + f'\n\nend {short}')
    return '\n\n'.join(out)


def whole(mod):
    s = open(path(K, mod)).read()
    s = s[s.index('/-!'):]
    return s.replace('\n@[expose] public section\n', '').replace('namespace ' + NS, 'namespace ') \
        .replace('end ' + NS, 'end ').rstrip()


parts = [f"/-! ### Carried from the kit, newer than the verifier's commit: {what}, from {mod} -/\n\n{carry(mod, h)}\n"
         for mod, what, h in CARRY]
out = '\n'.join(f'import Ruliology.CellularAutomata.Rule30{m}' for m in PINNED) + f'''

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

{chr(10).join(parts)}
{whole(WHOLE)}

end Rule30Submission
'''
sys.stdout.write(out)
print('carried', counts, 'quotes', out.count('"'), 'backslashes', out.count('\\'), 'lines', out.count('\n'),
      'bytes', len(out.encode()), file=sys.stderr)
