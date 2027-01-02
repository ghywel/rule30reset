"""claudeM5 (S55/S56 assembly, after S58's and S64's): derive a portal source Rule30Submission.lean from the kit form, for
the verifier's kit.

usage: python3 -I claudeM5_portal_form.py KIT_LEAN_DIR PIN_LEAN_DIR SPEC REACH > Rule30Submission.lean
KIT_LEAN_DIR is the lean/ directory of a checkout with the new kit commit, PIN_LEAN_DIR that of the verifier's kit. REACH
lists the declarations the headlines reach (reach_all.txt, written by S63's reach.lean). SPEC has one instruction a line:
  carry FILE | WHO      a module the verifier's kit lacks (FILE without the Rule30 prefix and .lean), in dependency order
  part FILE | WHO       a module the verifier's kit has, without some reached declarations: these are carried, the rest is imported
                        (WHO is new if these declarations are themselves part of the submission, S77)
  rest FILE             in the carried part of FILE, open the kit's namespace of the same name, for the imported rest (S77)
  also NAME             a declaration to carry although no proof term uses it (named in a simp call)
  staged FILE BLOCK     in carried FILE, evaluate the width-24 and width-26 gap checks in stages, from BLOCK (S57's)
  bands FILE            in carried FILE (SeedLeftSide), check the seed's left band in intervals of 3,200 ticks, as S54 did
Both changes only make a finite check fit the verifier's stack. The theorem each supplies is the kit's.
  whole FILE | WHAT     a module carried whole, last (a path ending in .lean is read from SPEC's directory)
Carried: the reached declarations, byte for byte in source order, each with its docstring, under the open, variable and
include lines in force there, in the same namespaces inside Rule30Submission. The rest is imported, and every reached
declaration of an imported module must be in the verifier's kit with the same text. Quotation marks inside comments are
dropped, because the source is embedded in the notebook as a string.
"""
import collections, os, re, sys
KIT, PIN, SPEC, REACH = sys.argv[1:5]
CA = 'Ruliology.CellularAutomata.'
GEN = re.compile(r"\.(match_\d+|eq_\d+|eq_def|proof_\d+|rec|casesOn|mk|noConfusion|noConfusionType|ctorIdx|recOn|below|brecOn|"
                 r"congr_simp|induct|inj|injEq|sizeOf_spec|instDecidableEq\w+)(\b|_)|\._")
HEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:public |private |protected |noncomputable )*"
                  r"(?:theorem|def|abbrev|structure|inductive|instance) ([^\s:({\[]+)")
TOP = re.compile(r"^(?:/-!|section\b|end\b|namespace\b|open\b|variable\b|include\b|set_option\b|attribute\b|universe\b|/--|local\b)")
SCOPE = re.compile(r"^(?:open|variable|include|set_option|local notation)\b")


def file(root, mod): return f'{root}/Ruliology/CellularAutomata/Rule30{mod}.lean'
def modname(f): return CA + 'Rule30' + f.replace('/', '.')


def decls(s):
    """[(full name, namespace, text, scope lines in force)] of a source text, in order"""
    lines = s.split('\n'); stack = []; scopes = [[]]; out = []; i = 0; n = len(lines); start = None
    while i < n:
        l = lines[i]
        m = re.match(r'(?:public )?namespace (\S+)', l)
        if m: stack.append(('n', m.group(1))); scopes.append([])
        elif re.match(r'(?:@\[expose\] )?(?:public )?(?:noncomputable )?section\b', l):
            stack.append(('s', '')); scopes.append(['noncomputable section'] if 'noncomputable' in l else [])
        elif re.match(r'end\b', l) and stack: stack.pop(); scopes.pop()
        elif SCOPE.match(l) and not l.rstrip().endswith(' in'):
            t = l
            while i + 1 < n and lines[i+1].startswith('  '): i += 1; t += '\n' + lines[i]
            scopes[-1].append(t)
        if l.startswith('/-!'):
            while '-/' not in lines[i]: i += 1
            start = None
        elif l.startswith('/--') or (SCOPE.match(l) and l.rstrip().endswith(' in')):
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


carry, also, staged, bands, whole, part, opened = [], set(), {}, set(), [], {}, set()
for l in open(SPEC):
    if not l.strip() or l.startswith('#'): continue
    word, rest = l.rstrip('\n').split(' ', 1); f, _, what = (x.strip() for x in rest.partition('|'))
    if word == 'carry': carry.append((f, what))
    elif word == 'part': carry.append((f, what)); part[f] = set()
    elif word == 'also': also.add(CA + f)
    elif word == 'staged': f, b = f.split(); staged[f] = os.path.join(os.path.dirname(SPEC), b)
    elif word == 'bands': bands.add(f)
    elif word == 'rest': opened.add(f)
    elif word == 'whole': whole.append((f, what))
    else: raise SystemExit('unknown instruction ' + l)
reach = collections.defaultdict(set)
for l in open(REACH):
    m, name = l.split(); reach[m].add(name)
text = lambda t: re.sub(r'\s+', ' ', re.sub(r'/--.*?-/', '', t, flags=re.S)).strip()
carried = {modname(f) for f, _ in carry}; new = {modname(f) if not f.endswith('.lean') else f[:-5] for f, _ in whole}
imports, atpin = [], {}
for m, names in sorted(reach.items()):
    f = m.replace(CA + 'Rule30', '').replace('.', '/')
    if (m in carried and f not in part) or m in new: continue
    assert os.path.exists(file(PIN, f)), ('not in the verifier\'s kit and not carried', m)
    imports.append(m)
    old = {d[0]: text(d[2]) for d in decls(open(file(PIN, f)).read())}
    now = {d[0]: text(d[2]) for d in decls(open(file(KIT, f)).read())}
    ctx = re.compile('|'.join(re.escape(h) + r'(\.|$)' for h in old))
    names = {x for x in names if not GEN.search(x)}
    if f in part:
        part[f] = {x for x in names if not ctx.match(x)}; assert part[f], ('nothing to carry', f); names = names - part[f]
    assert all(ctx.match(x) for x in names), ('newer than the verifier\'s kit', m, [x for x in names if not ctx.match(x)])
    diff = [x for x in names if x in now and old.get(x) != now[x]]
    if diff: print('text differs from the verifier\'s kit:', m, diff, file=sys.stderr)
    for x in old: atpin.setdefault(x.rsplit('.', 1)[0], set()).add(x)

STAGE = {'halvingPack', 'halvingPack_eq', 'halvingPlanes', 'halvingPlanes_eq', 'shallowExclude', 'shallowExclude_eq',
         'gapStages', 'exclude_of_staged'}


def band_block(s):
    """SeedLeftSide with its five long runs replaced by 25 shorter ones; every value is proved from the one before"""
    a = s.index('/-- The band at tick 16000'); b = s.index("/-- The single seed's left band"); c = s.index('/-! ### From the band')
    v, prev, start, steps, out = 1, '1', 0, [], []
    while start < 77920:
        n = min(3200, 77920 - start); end = start + n
        for _ in range(n): v = ((v << 2) ^ ((v << 1) | v)) % (1 << 58289)
        here = f'band{end}' if end < 77920 else 'A0 % 2 ^ 58289'
        if end < 77920: out.append(f'/-- The band at tick {end}. -/\nprivate def {here} : Nat := {hex(v)}\n')
        out.append(f'private theorem gap{end} : rowAt 58289 {prev} {n} = {here} := by\n'
                   f'  rw [← bandRun_eq 58289 {n.bit_length()} {n} {prev} (by decide)]\n  decide +kernel\n')
        steps.append((n, end)); prev, start = here, end
    wrap = lambda xs: '    ' + ',\n    '.join(', '.join(xs[i:i+8]) for i in range(0, len(xs), 8))
    plus = ' + '.join(str(n) for n, _ in steps); head = s[b:s.index('  rw [show (77920', b)]
    out.append(head + f'  rw [show (77920 : Nat) = {plus} from rfl,\n' + wrap(["rowAt_add'"] * (len(steps) - 1)) + ',\n' +
               wrap([f'gap{e}' for _, e in steps]) + ']\n')
    names = {f'gap{e}' for _, e in steps} | {f'band{e}' for _, e in steps}
    return s[:a] + '\n'.join(out) + '\n' + s[c:], names


picked, spaces = [], collections.defaultdict(set)
for f, who in carry:
    assert f in part or not os.path.exists(file(PIN, f)), ('in the verifier\'s kit', f)
    s = open(file(KIT, f)).read(); sealed = not re.search(r'public (?:noncomputable )?section', s); more = set()
    if f in staged:
        plain = re.search(r'set_option maxRecDepth 250000 in\nprivate theorem gap_excl_24 .*?\nset_option maxRecDepth 250000 in\n'
                          r'private theorem gap_excl_26 [^\n]*\n', s, re.S).group(0)
        gap = open(staged[f]).read().replace('gap24 ', 'gap_excl_24 ').replace('gap26 ', 'gap_excl_26 ')
        gap = re.sub(r'(?m)^set_option .*\n', '', gap)
        s = s.replace(plain, gap.replace('private theorem gap_excl_', 'set_option maxRecDepth 250000 in\nprivate theorem gap_excl_'))
        more = STAGE
    gone = set()
    if f in bands:
        before = {d[0] for d in decls(s)}; s, more = band_block(s); gone = before - {d[0] for d in decls(s)}
    ds = decls(s); own = {d[0] for d in ds}
    want = {n for n in (part[f] if f in part else reach[modname(f)]) | (also & own)
            if n not in gone and (n in own or not (GEN.search(n) or any(n.startswith(o + '.') for o in own)))}
    assert want <= own, (f, sorted(want - own)[:9])
    rows = [d for d in ds if d[0] in want or d[0].rsplit('.', 1)[1] in more]
    picked.append((f, who, sealed, rows))
    for d in rows: spaces[d[1]].add(d[0])


def known(target, ns):
    """the full namespace an `open` target means here, or None if this source has none"""
    names = [target if target.startswith(CA) else CA + target] + [p + '.' + target for p in (ns, ns.rsplit('.', 1)[0])]
    for t in names:
        if t in atpin or any(s == t or s.startswith(t + '.') for s in spaces): return t
    return None


def scoped(line, ns):
    flat = ' '.join(line.split())
    m = re.match(r'local notation "[^"]*" => (\S+)', flat)
    if m: return line if ns + '.' + m.group(1) in spaces[ns] else None
    if not flat.startswith('open '): return line
    m = re.match(r'open (\S+) \(([^()]*)\)$', flat)
    if m:
        t = known(m.group(1), ns)
        keep = [x for x in m.group(2).split() if t and t + '.' + x in spaces.get(t, set()) | atpin.get(t, set())]
        return f"open {m.group(1)} ({' '.join(keep)})" if keep else None
    assert '(' not in flat, flat
    keep = [x for x in flat.split()[1:] if x in ('Classical', 'Ruliology.CellularAutomata') or known(x, ns)]
    return 'open ' + ' '.join(keep) if keep else None


inside = lambda t: re.sub(r'Ruliology\.CellularAutomata\.(Rule30\w+)', lambda m: m.group(1)
                          if any((s + '.').startswith(m.group(0) + '.') for s in spaces) else m.group(0), t)
parts, counts = [], {}
for f, who, sealed, rows in picked:
    groups = []; counts[f] = len(rows)
    for name, ns, body, scope in rows:
        sc = tuple(x for x in (scoped(v, ns) for v in scope) if x)
        if sealed: body = re.sub(r'^(?=(?:theorem|def) )', 'private ', body, count=1, flags=re.M)
        body = re.sub(r'^(?:@\[expose\] )?public ', '', body, flags=re.M)
        if groups and groups[-1][:2] == (ns, sc): groups[-1][2].append(body)
        else: groups.append((ns, sc, [body]))
    out = []
    for ns, sc, bodies in groups:
        dark = 'noncomputable section' in sc; lines = [x for x in sc if x != 'noncomputable section']
        short = ns.replace(CA, '')
        out.append(f'namespace {short}\n' + f'open {ns}\n' * (f in opened) + 'noncomputable section\n' * dark + ''.join(x + '\n' for x in lines) + '\n' +
                   '\n\n'.join(bodies) + '\n\n' + 'end\n' * dark + f'end {short}')
    note = ', with two finite checks evaluated in stages' if f in staged else ', with one finite check split' if f in bands else ''
    title = f'New, for the kit module Rule30{f}' if who == 'new' else f'{who}: the declarations used from Rule30{f}{note}'
    parts.append(inside(f"/-! ### {title} -/\n\n" + '\n\n'.join(out) + '\n'))
for f, what in whole:
    s = open(file(KIT, f) if not f.endswith('.lean') else os.path.join(os.path.dirname(SPEC), f)).read()
    s = s[s.index('/-!'):].replace('\n@[expose] public section\n', '')
    parts.append(inside(s.replace('namespace ' + CA, 'namespace ').replace('end ' + CA, 'end ')).rstrip() + '\n')
out = ''.join(f'import {m}\n' for m in imports) + '''
set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

''' + '\n'.join(parts) + '\nend Rule30Submission\n'
out = re.sub(r'/-.*?-/', lambda m: m.group(0).replace('"', ''), out, flags=re.S)
sys.stdout.write(out)
print('imports', len(imports), 'carried', counts, 'quotes', out.count('"'), 'backslashes', out.count('\\'),
      'lines', out.count('\n'), 'bytes', len(out.encode()), file=sys.stderr)
