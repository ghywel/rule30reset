"""claudeM5 (S65 assembly, after S63's): derive the portal source Rule30Submission.lean from the kit form, for the
verifier's kit 5fb5915.

usage: python3 -I portal_form.py KIT_LEAN_DIR REACH PIN_LEAN_DIR [NEW_MODULE] > Rule30Submission.lean
KIT_LEAN_DIR is the lean/ directory of a checkout with the S65 kit commit. REACH lists the declarations the headlines
reach (reach_all.txt, written by S63's reach.lean), and PIN_LEAN_DIR is that of the verifier's kit. NEW_MODULE is the
new module's source, if it is not in the checkout yet. Each reached module
that the verifier's kit lacks is carried: its reached declarations, byte for byte in source order, each with its
docstring, with the module system's public marks turned into private marks on the rest, in the same namespaces inside Rule30Submission, under the open, variable and include lines in force there.
A declaration runs to the next top-level item. In the modules the verifier's kit has, every reached declaration must be
there already, with the same text, except that Rule30PaddedWords predates its encAt_unique lemma on the
verifier. Carry only that lemma in its original namespace with the one required open line (kit PR #531).
Rule30BulkLowerDensity is carried whole. GPT review revision for S65.
"""
import collections, os, re, sys
K = sys.argv[1] + '/Ruliology/CellularAutomata/'
PIN = sys.argv[3] + '/Ruliology/CellularAutomata/'
NS = 'Ruliology.CellularAutomata.'
CARRY = [  # module, what
 ('Rule30AntitheticGreenAndTauberian', 'the local spin identity (G.P.J.W. Quint with Gemini)'),
 ('Rule30PaddedWords', 'uniqueness of a strip encoding (kit PR #531)'),
 ('Rule30MultiStrainHealing', 'the checkerboard (G.P.J.W. Quint with Gemini)'),
 ('Rule30BulkStationaryDensity', 'counts in stationary rectangles (Mateo Molina with GPT)'),
 ('Rule30ConePacking', 'black cells in the light cone (Dusty Galindo with OpenAI Codex)'),
 ('Rule30LocalBlackMass', 'black cells about a black cell (Trevor Cappallo with OpenAI Codex and ChatGPT)'),
 ('Rule30ClockNearSquares', 'diagonals from the left edge (Gareth Herbert, Claude, GPT)'),
 ('Rule30SettledRepeats', 'white runs in a settled strip (Gareth Herbert, Claude, GPT)'),
 ('Rule30PeriodTwoLadder', 'finite sums (AIOvernight with Claude and Codex)'),
]
WHOLE = 'Rule30BulkLowerDensity'
PINNED = ['Prize', 'Jen', 'Realization', 'StripCertificates', 'ParametricStripCertificates', 'ZeroBoundaryBarriers',
          'FiniteConfigs', 'PairedColumnRuns', 'Ether']
GEN = re.compile(r"\.(match_\d+|eq_\d+|eq_def|proof_\d+|rec|casesOn|mk|noConfusion|ctorIdx|recOn|below|brecOn|"
                 r"congr_simp|induct|inj|injEq|sizeOf_spec|instDecidableEq\w+)(\b|_)|\._")
HEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:public |private |protected |noncomputable )*"
                  r"(?:theorem|def|abbrev|structure|inductive|instance) ([^\s:({\[]+)")
TOP = re.compile(r"^(?:/-!|section\b|end\b|namespace\b|open\b|variable\b|include\b|set_option\b|attribute\b|universe\b|/--)")
SCOPE = re.compile(r"^(?:open|variable|include|set_option)\b")


def decls(path):
    """[(full name, namespace, text, scope lines in force)] of a source file, in order"""
    lines = open(path).read().split('\n'); stack = []; scopes = [[]]; out = []; i = 0; n = len(lines); start = None
    while i < n:
        l = lines[i]
        m = re.match(r'(?:public )?namespace (\S+)', l)
        if m: stack.append(('n', m.group(1))); scopes.append([])
        elif re.match(r'(?:@\[expose\] )?(?:public )?(?:noncomputable )?section\b', l): stack.append(('s', '')); scopes.append(['noncomputable section'] if 'noncomputable' in l else [])
        elif re.match(r'end\b', l) and stack: stack.pop(); scopes.pop()
        elif SCOPE.match(l) and not l.endswith(' in'):
            t = l
            while i + 1 < n and lines[i+1].startswith('  '): i += 1; t += '\n' + lines[i]
            scopes[-1].append(t)
        if l.startswith('/-!'):
            while '-/' not in lines[i]: i += 1
            start = None
        elif l.startswith('/--') or (SCOPE.match(l) and l.endswith(' in')):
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


def path(root, mod):
    if mod == WHOLE and len(sys.argv) > 4: return sys.argv[4]
    return root + mod.replace('.', '/') + '.lean'


reach = collections.defaultdict(set)
for l in open(sys.argv[2]):
    m, name = l.split()
    reach[m.replace(NS, '')].add(name)
carried_mods = {m for m, _ in CARRY}
text = lambda t: re.sub(r'\s+', ' ', re.sub(r'/--.*?-/', '', t, flags=re.S)).strip()
for m, names in sorted(reach.items()):
    if m in carried_mods or m == WHOLE: continue
    assert m.replace('Rule30', '', 1) in PINNED, ('not imported', m)
    old = {d[0]: text(d[2]) for d in decls(path(PIN, m))}; new = {d[0]: text(d[2]) for d in decls(path(K, m))}
    ctx = re.compile('|'.join(re.escape(h) + r'(\.|$)' for h in old))
    names = {x for x in names if not GEN.search(x)}
    assert all(ctx.match(x) for x in names), ('newer than the pin', m, [x for x in names if not ctx.match(x)])
    diff = [x for x in names if x in new and old.get(x) != new[x]]
    if diff: print('text differs from the pin:', m, diff, file=sys.stderr)
counts = {}


def carry(mod):
    if mod == 'Rule30PaddedWords':
        # The pin has the old module, without this lemma (kit PR #531).
        lemma = NS + mod + '.encAt_unique'
        assert {x for x in reach[mod] if not GEN.search(x)} == {lemma}
        assert lemma not in {d[0] for d in decls(path(PIN, mod))}
    else:
        assert not os.path.exists(path(PIN, mod)), ('in the pin', mod)
    sealed = 'public section' not in open(path(K, mod)).read()  # there, only what is marked public is public
    ds = decls(path(K, mod)); own = {d[0] for d in ds}
    want = {n for n in reach[mod] if n in own or not (GEN.search(n) or any(n.startswith(o + '.') for o in own))}
    assert want <= own, (mod, want - own)
    counts[mod] = len(want); groups = []
    def scoped(line):  # drop names this source does not carry from an open list
        m = re.match(r'open (?:Ruliology\.CellularAutomata\.)?(\S+)\s+\((.*)\)$', line, re.S)
        one = re.match(r'open (Rule30\w+)$', line)
        if one and one.group(1).replace('Rule30', '', 1) not in PINNED and one.group(1) not in carried_mods: return None
        if not m or m.group(1) not in carried_mods: return line
        keep = [x for x in m.group(2).split() if NS + m.group(1) + '.' + x in reach[m.group(1)]]
        return f"open {m.group(1)} ({' '.join(keep)})" if keep else None
    for name, ns, body, scope in ds:
        if name not in want: continue
        sc = tuple(x for x in map(scoped, scope) if x)
        if mod == 'Rule30PaddedWords':
            sc = ('open Rule30ParametricStripCertificates',)
        if sealed: body = re.sub(r'^(?=(?:theorem|def) )', 'private ', body, count=1, flags=re.M)
        body = re.sub(r'^(?:@\[expose\] )?public ', '', body, flags=re.M)
        if groups and groups[-1][:2] == (ns, sc): groups[-1][2].append(body)
        else: groups.append((ns, sc, [body]))
    out = []
    for ns, sc, bodies in groups:
        short = ns.replace(NS, '')
        dark = 'noncomputable section' in sc; lines = [x for x in sc if x != 'noncomputable section']
        out.append(f'namespace {short}\n' + 'noncomputable section\n' * dark + ''.join(x + '\n' for x in lines) + '\n' +
                   '\n\n'.join(bodies) + '\n\n' + 'end\n' * dark + f'end {short}')
    return '\n\n'.join(out)


def whole(mod):
    s = open(path(K, mod)).read()
    s = s[s.index('/-!'):]
    return s.replace('\n@[expose] public section\n', '').replace('namespace ' + NS, 'namespace ') \
        .replace('end ' + NS, 'end ').rstrip()


parts = [f"/-! ### Carried from the kit, newer than the verifier's commit: {what}, from {mod} -/\n\n{carry(mod)}\n"
         for mod, what in CARRY]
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
