"""claudeM5 (S69 and S70 assembly, after S68's): derive the portal source Rule30Submission.lean from the kit form, for the
verifier's kit 5fb5915.

usage: python3 -I portal_form.py S69|S70 KIT_LEAN_DIR REACH PIN_LEAN_DIR > Rule30Submission.lean
KIT_LEAN_DIR is the lean/ directory of a checkout with the submission's kit commit. REACH lists the declarations the headlines
reach (reach_all.txt, written by reach.lean), and PIN_LEAN_DIR is that of the verifier's kit. Each reached module
that the verifier's kit lacks is carried: its reached declarations, byte for byte in source order, each with its
docstring, with the module system's public marks turned into private marks on the rest, in the same namespaces inside
Rule30Submission, under the open, variable and include lines in force there. A declaration runs to the next top-level
item. In the modules the verifier's kit has, every reached declaration must be there already, with the same text.
The submission's own module is carried whole.
"""
import collections, os, re, sys
WHICH = sys.argv.pop(1)
K = sys.argv[1] + '/Ruliology/CellularAutomata/'
PIN = sys.argv[3] + '/Ruliology/CellularAutomata/'
NS = 'Ruliology.CellularAutomata.'
NEEDED = [  # module, what
 ('Rule30RootedWhiteReturns', 'the first diagonal to lose a clock'),
 ('Rule30RecurrentStrip', 'a common clock of a prefix'),
 ('Rule30RelaxedWindows', 'a clock for every prefix'),
 ('Rule30ClockReach', 'the recurrent copy of a settled left side'),
]
STRIKES = [('Rule30Strikes', 'the clusters of black cells and their strikes'),
           ('Rule30StrikePeriods', 'which strikes repeat')]
CARRY, WHOLE = {
 'S69': (NEEDED + [('Rule30PeriodTwoLadder', 'finite sums')] + STRIKES, ['Rule30StrikeRuns']),
 'S70': (NEEDED + [('Rule30ZeroWallDiagonals', 'counting below a number')] + STRIKES, ['Rule30StrikeEdge']),
}[WHICH]
PINNED = ['Jen', 'Prize', 'Realization', 'FiniteConfigs', 'LightCone', 'Diagonals', 'FiniteDiagonals', 'LeftUnbounded',
          'AgedLeftDiagonals']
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
    return root + mod.replace('.', '/') + '.lean'


reach = collections.defaultdict(set)
for l in open(sys.argv[2]):
    m, name = l.split()
    reach[m.replace(NS, '')].add(name)
carried_mods = {m for m, _ in CARRY}
text = lambda t: re.sub(r'\s+', ' ', re.sub(r'/--.*?-/', '', t, flags=re.S)).strip()
for m, names in sorted(reach.items()):
    if m in carried_mods or m in WHOLE: continue
    assert m.replace('Rule30', '', 1) in PINNED, ('not imported', m)
    old = {d[0]: text(d[2]) for d in decls(path(PIN, m))}; new = {d[0]: text(d[2]) for d in decls(path(K, m))}
    ctx = re.compile('|'.join(re.escape(h) + r'(\.|$)' for h in old))
    names = {x for x in names if not GEN.search(x)}
    assert all(ctx.match(x) for x in names), ('newer than the pin', m, [x for x in names if not ctx.match(x)])
    diff = [x for x in names if x in new and old.get(x) != new[x]]
    if diff: print('text differs from the pin:', m, diff, file=sys.stderr)
counts = {}


def carry(mod):
    assert not os.path.exists(path(PIN, mod)), ('in the pin', mod)
    sealed = 'public section' not in open(path(K, mod)).read()  # there, only what is marked public is public
    ds = decls(path(K, mod)); own = {d[0] for d in ds}
    want = {n for n in reach[mod] if n in own or not (GEN.search(n) or any(n.startswith(o + '.') for o in own))}
    assert want <= own, (mod, want - own)
    counts[mod] = len(want); groups = []
    def scoped(line):  # drop names this source does not carry from an open list
        m = re.match(r'open (?:Ruliology\.CellularAutomata\.)?(\S+)\s+\((.*)\)$', line, re.S)
        if re.match(r'open [\w. ]+$', line) and line != 'open Ruliology.CellularAutomata':  # whole namespaces: keep those here
            names = [n.replace(NS, '') for n in line.split()[1:]]
            names = [n for n in names if n in carried_mods or n.replace('Rule30', '', 1) in PINNED]
            return 'open ' + ' '.join(names) if names else None
        if m and m.group(1).replace('Rule30', '', 1) not in PINNED and m.group(1) not in carried_mods: return None
        if not m or m.group(1) not in carried_mods: return line
        keep = [x for x in m.group(2).split() if NS + m.group(1) + '.' + x in reach[m.group(1)]]
        return f"open {m.group(1)} ({' '.join(keep)})" if keep else None
    for name, ns, body, scope in ds:
        if name not in want: continue
        sc = tuple(x for x in map(scoped, scope) if x)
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
    return s.replace('\n@[expose] public section\n', '\n').replace('@[expose] ', '').replace('namespace ' + NS, 'namespace ') \
        .replace('end ' + NS, 'end ').rstrip()


parts = [f"/-! ### Carried from the kit, newer than the verifier's commit: {what}, from {mod} -/\n\n{carry(mod)}\n"
         for mod, what in CARRY]
out = '\n'.join(f'import Ruliology.CellularAutomata.Rule30{m}' for m in PINNED) + f'''

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

{chr(10).join(parts)}
{(chr(10) * 2).join(whole(m) for m in WHOLE)}

end Rule30Submission
'''
sys.stdout.write(out)
print('carried', counts, 'quotes', out.count('"'), 'backslashes', out.count('\\'), 'lines', out.count('\n'),
      'bytes', len(out.encode()), file=sys.stderr)
