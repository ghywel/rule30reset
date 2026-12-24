"""claudeM5 (S58 assembly): derive the portal source Rule30Submission.lean for the verifier's kit pin.

usage: python3 -I portal_form.py KIT_CLONE REV carry-base.txt GAP_BLOCK imports.txt > Rule30Submission.lean
  KIT_CLONE       a clone of the kit holding commit REV (only its git objects are read)
  REV             kit main with #802's revision and the S58 kit commit on top
  carry-base.txt  the reached declarations missing at the pin (reach58.lean, S57's carry.py)
  GAP_BLOCK       S57's staged evaluation of the width-24 and width-26 gap checks (s57/assembly/kit/gap_block.lean)

The verifier builds against kit 5fb5915. Every kit constant the proof reaches is either identical there or missing
there. From each module with missing constants this keeps, byte for byte, the declarations the proof reaches and every
structural command (namespace, section, end, open, variable, set_option), in a nested namespace
Rule30Submission.Rule30<Name>. Module headers, module docstrings, comments and unreached declarations are dropped; an
`open` of a module that is not carried is dropped, and an `open NS (names)` of a carried one keeps the carried names.
One proof changes: the two gap checks are evaluated in stages, so that they fit the verifier's stack.
"""
import re
import subprocess
import sys

H, Q, G, C, M = 'Herbert and collaborators', 'Quint and Gemini', 'Galindo', 'Cappallo', 'Molina and collaborators'
D = 'Ruliology/CellularAutomata/'
CARRY = [  # (module, author, file, home namespace), in dependency order
    ('SuperluminalWaves', C, None, None),
    ('WhiteTenWall', C, None, None),
    ('EvasivenessCertificate', C, None, None),
    ('AlternatingPreimageSync', M, None, None),
    ('ErrorEdge', H, None, None),
    ('ForcingSets', C, None, None),
    ('EdgeLocation', C, None, None),
    ('RootedWhiteReturns', H, None, None),
    ('RecurrentStrip', H, None, None),
    ('RelaxedWindows', H, None, None),
    ('DoublingLanes', Q, None, None),
    ('FirstLossBounds', Q, None, None),
    ('ReusableWire', G, None, None),
    ('EffectiveCyclicStrips', M, None, None),
    ('DrivenWest', H, 'Rule30Certificates/DrivenWest', 'Rule30DrivenWest'),
    ('DrivenCarpet', H, 'Rule30Certificates/DrivenCarpet', 'Rule30DrivenWindow.Carpet'),
    ('DrivenWindow', H, None, None),
    ('DrivenWireRate', H, 'Rule30Certificates/DrivenWireRate', 'Rule30DrivenWindow.WireLog'),
    ('DrivenLogWindow', H, None, None),
    ('PeriodThreeCoupledEntry', 'bair82', None, None),
    ('PeriodFourCoupled0011', '', None, None),
    ('ClockReach', H, None, None),
    ('BlackClockReach', None, None, None),
    ('CoupledClockEntry', None, None, None),
    ('DrivenClockWindow', None, None, None),
]
CARRY = [(t, a, f or 'Rule30' + t, n or 'Rule30' + t) for t, a, f, n in CARRY]
UNCARRIED = ['PeriodThreeEntry', 'PeriodThreeEntryTables', 'PeriodThreeCoupled001', 'RunTransitions', 'ThreePhaseReturn',
             'EveryKStatement', 'EveryKCascade', 'EveryKInverse', 'BinaryLimits', 'ResetCompactness', 'EveryKLine',
             'DrivenFront', 'DrivenWallRate', 'RingOrbits', 'MovingWaves', 'DiagonalWords', 'SeedLeftSide',
             'AlgebraicDegree', 'LinearComplexity']
DROP_OPENS = {p + 'Rule30' + m for m in UNCARRIED for p in ('', 'Ruliology.CellularAutomata.')}
IMPORTS = open(sys.argv[5]).read().split() if len(sys.argv) > 5 else []
EXTRA = {'or_opposite'}  # named in a carried simp call, though the proof term does not use it
NOT_AT_PIN = {'F_linear_bounds', 'forced_front_400_left_side'}  # named in a carried open, missing at the pin, unused
KEPT = {}
MAIN = 'ef77d0f'  # kit main; a module is labelled "revised" when REV changes it
HEADER = '''
/-! Black runs, coupled periodic windows and masked windows limited by a settled western clock in Rule 30.
Compatibility version for the verifier's kit 5fb5915. The kit excerpts below supply the declarations the
proof uses from modules that kit predates. The new results are in the last three namespaces,
Rule30BlackClockReach, Rule30CoupledClockEntry and Rule30DrivenClockWindow. -/'''

kit, REV, base_file, gap_file = sys.argv[1:5]


def strip_aux(n):
    parts = n.split('.')
    while len(parts) > 1 and (parts[-1].startswith('_') or parts[-1].isdigit()):
        parts.pop()
    return '.'.join(parts)


needed = {strip_aux(l.strip()) for l in open(base_file) if l.strip()}
roots = sorted({n.split('.')[0] for _, _, _, n in CARRY}, key=len, reverse=True)
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*'
                  r'(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom|example)\b\s*([^\s(:{\[]*)')
CONTEXT = re.compile(r'^(namespace|end|section|open|variable|universe|set_option|noncomputable section|attribute)\b')
used = set()


def chunks(text):
    """Split at column-0 lines outside block comments."""
    out, cur, depth = [], [], 0
    for line in text.splitlines(keepends=True):
        starts = depth == 0 and line[:1] not in ('', ' ', '\t', '\n', ')', ']', '}', '|')
        if starts and cur:
            out.append(cur)
            cur = []
        cur.append(line)
        depth = max(depth + line.count('/-') - line.count('-/'), 0)
    if cur:
        out.append(cur)
    return [''.join(c) for c in out]


def extract(tag, path, home_ns):
    text = subprocess.check_output(['git', '-C', kit, 'show', f'{REV}:lean/{D}{path}.lean'], text=True)
    if tag == 'FirstLossBounds':
        plain = re.search(r'set_option maxRecDepth 250000 in\nprivate theorem gap_excl_24 .*?\nset_option maxRecDepth '
                          r'250000 in\nprivate theorem gap_excl_26 [^\n]*\n', text, re.S).group(0)
        gap = open(gap_file).read().replace('gap24 ', 'gap_excl_24 ').replace('gap26 ', 'gap_excl_26 ')
        gap = re.sub(r'(?m)^set_option .*\n', '', gap)
        gap = gap.replace('private theorem gap_excl_', 'set_option maxRecDepth 250000 in\nprivate theorem gap_excl_')
        text = text.replace(plain, 'section StagedGapChecks\n' + gap + '\nend StagedGapChecks\n')
    stage = {'halvingPack', 'halvingPack_eq', 'halvingPlanes', 'halvingPlanes_eq', 'shallowExclude', 'shallowExclude_eq',
             'gapStages', 'exclude_of_staged'}
    ns, kept, pending = [], [], []
    prefix = lambda: '.'.join(part for kind, part in ns if kind == 'namespace')
    home = 'Ruliology.CellularAutomata.' + home_ns + '.'
    KEPT[home_ns] = set()
    for c in chunks(text):
        first = c.split('\n', 1)[0]
        if first.startswith(('module', 'public import', 'import', '@[expose] public section', '/-!', '--')):
            pending = []
            continue
        if first.startswith('/--') or re.match(r'^@\[[^\]]*\]\s*$', first) or \
                (re.match(r'^(open|set_option)\b', first) and first.rstrip().endswith(' in')):
            pending.append(c)
            continue
        m = DECL.match(first)
        if m:
            decl = m.group(2)
            full = (prefix() + '.' + decl) if prefix() and decl else decl
            hit = {n for n in needed if n == full or n.startswith(full + '.')} if decl else set()
            if hit or decl in stage or decl in EXTRA:
                used.update(hit)
                kept.extend(pending)
                kept.append(c)
                if full.startswith(home):
                    KEPT[home_ns].add(full[len(home):])
            pending = []
            continue
        pending = []
        local = re.match(r'^local notation "[^"]*" => (\S+)', first)
        if local:
            if local.group(1) in KEPT[home_ns]:
                kept.append(c)
            continue
        if not CONTEXT.match(first):
            raise SystemExit(f'unclassified chunk in {tag}: {first[:80]!r}')
        word = first.split()[0]
        if word == 'namespace':
            ns.append(('namespace', first.split()[1]))
        elif word == 'section':
            ns.append(('section', first.split()[1] if len(first.split()) > 1 else ''))
        elif word == 'end' and ns:
            ns.pop()
        elif word == 'open':
            flat = ' '.join(c.split())
            listed = re.match(r'^open (\S+) \(([^()]*)\)$', flat)
            if listed:
                target, names = listed.group(1), [n for n in listed.group(2).split() if n not in NOT_AT_PIN]
                if target in DROP_OPENS or not names:
                    continue
                short = target.replace('Ruliology.CellularAutomata.', '')
                if short in KEPT:
                    keep = [n for n in names if n in KEPT[short]]
                    if not keep:
                        continue
                    names = keep
                c = 'open ' + target + ' (' + ' '.join(names) + ')\n'
            else:
                assert '(' not in flat and ' in' not in flat, flat
                rest = [n for n in flat.split()[1:] if n not in DROP_OPENS]
                if not rest:
                    continue
                c = 'open ' + ' '.join(rest) + '\n'
        kept.append(c)
    body = ''.join(kept)
    for r in roots:
        body = re.sub(r'Ruliology\.CellularAutomata\.' + r + r'(?=[\s.)])', 'Rule30Submission.' + r, body)
    return re.sub(r'(?m)^(namespace|end) Ruliology\.CellularAutomata$', r'\1 Rule30Submission', body)


def main():
    out = []
    for tag, author, path, home_ns in CARRY:
        body = extract(tag, path, home_ns).rstrip()
        if author is None:
            label = 'new.'
        else:
            same = subprocess.run(['git', '-C', kit, 'diff', '--quiet', MAIN, REV, '--', f'lean/{D}{path}.lean']).returncode == 0
            source = 'kit pull request 802, revised' if tag == 'ClockReach' else 'kit ' + MAIN + ('' if same else ', revised')
            label = (f'({author}), ' if author else '') + source + '. The declarations this proof uses.'
        out.append(f'\n/- Rule30{tag} {label} -/' if author else f'\n/- Rule30{tag}, {label} -/')
        out.append(body)
    missing = needed - used
    assert not missing, sorted(missing)[:20]
    print('\n'.join('import Ruliology.CellularAutomata.' + m for m in IMPORTS))
    print(HEADER)
    print('open Ruliology.CellularAutomata')
    print('\n'.join(out))


main()
