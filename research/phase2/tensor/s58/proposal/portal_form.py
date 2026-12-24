"""Derive the portal source Rule30Submission.lean for the verifier's kit pin (5fb5915).

usage: python3 -I portal_form.py KIT_CLONE Rule30BlackClockReach.lean carry-base.txt > Rule30Submission.lean
"""
import re
import subprocess
import sys

MAIN = 'ef77d0f97dba0e744a03ae0a3678d5e03a9e8b1d'
# (tag, credit, git_rel_path, home_ns_suffix)
CARRY = [
    ('EdgeLocation', 'Cappallo',
     'lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean', 'Rule30EdgeLocation'),
    ('RootedWhiteReturns', 'Herbert and collaborators',
     'lean/Ruliology/CellularAutomata/Rule30RootedWhiteReturns.lean', 'Rule30RootedWhiteReturns'),
    ('RecurrentStrip', 'Herbert and collaborators',
     'lean/Ruliology/CellularAutomata/Rule30RecurrentStrip.lean', 'Rule30RecurrentStrip'),
    ('RelaxedWindows', 'Herbert and collaborators',
     'lean/Ruliology/CellularAutomata/Rule30RelaxedWindows.lean', 'Rule30RelaxedWindows'),
    ('DoublingLanes', 'Quint and Gemini',
     'lean/Ruliology/CellularAutomata/Rule30DoublingLanes.lean', 'Rule30DoublingLanes'),
    ('FirstLossBounds', 'Quint and Gemini',
     'lean/Ruliology/CellularAutomata/Rule30FirstLossBounds.lean', 'Rule30FirstLossBounds'),
    ('ReusableWire', 'Galindo',
     'lean/Ruliology/CellularAutomata/Rule30ReusableWire.lean', 'Rule30ReusableWire'),
    ('DrivenCarpet', 'Herbert and collaborators',
     'lean/Ruliology/CellularAutomata/Rule30Certificates/DrivenCarpet.lean', 'Rule30DrivenWindow.Carpet'),
    ('DrivenLogWindow', 'Herbert and collaborators',
     'lean/Ruliology/CellularAutomata/Rule30DrivenLogWindow.lean', 'Rule30DrivenLogWindow'),
]
UNCARRIED = [
    'ErrorEdge', 'ThreePhaseReturn', 'EveryKStatement', 'EveryKCascade', 'EveryKInverse',
    'BinaryLimits', 'ResetCompactness', 'EveryKLine', 'DrivenWindow', 'DrivenWireRate',
    'DrivenWallRate', 'DrivenFront', 'DrivenWest', 'EffectiveCyclicStrips',
]
EXTRA = {}
DROP_OPENS = {p + 'Rule30' + m for m in UNCARRIED for p in ('', 'Ruliology.CellularAutomata.')}
KEPT = {}

kit, main_src, base_file = sys.argv[1:4]
REV = subprocess.check_output(['git', '-C', kit, 'rev-parse', 'HEAD'], text=True).strip()


def strip_aux(n):
    parts = n.split('.')
    while len(parts) > 1 and (parts[-1].startswith('_') or parts[-1].isdigit()):
        parts.pop()
    return '.'.join(parts)


needed = {strip_aux(l.strip()) for l in open(base_file) if l.strip()}
ns_roots = {ns.split('.')[0] for _, _, _, ns in CARRY}

DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom|example)\b\s*([^\s(:{\[]*)'
)
CONTEXT = re.compile(r'^(namespace|end|section|open|variable|universe|set_option|noncomputable section|attribute)\b')


def show(path):
    return subprocess.check_output(['git', '-C', kit, 'show', REV + ':' + path], text=True)


def chunks(text):
    out, cur, depth = [], [], 0
    for line in text.splitlines(keepends=True):
        starts = depth == 0 and line[:1] not in ('', ' ', '\t', '\n', ')', ']', '}', '|')
        if starts and cur:
            out.append(cur)
            cur = []
        cur.append(line)
        depth += line.count('/-') - line.count('-/')
        depth = max(depth, 0)
    if cur:
        out.append(cur)
    return [''.join(c) for c in out]


def extract(tag, path, home_ns):
    text = show(path)
    ns = []
    kept, pending = [], []
    full_prefix = lambda: '.'.join(part for kind, part in ns if kind == 'namespace')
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
            full = (full_prefix() + '.' + decl) if full_prefix() and decl else decl
            want = full in needed or full in EXTRA.get(tag, ())
            if not want and decl:
                want = any(n.startswith(full + '.') for n in needed)
            if want:
                kept.extend(pending)
                kept.append(c)
                if full.startswith(home):
                    KEPT[home_ns].add(full[len(home):])
            pending = []
            continue
        pending = []
        if CONTEXT.match(first):
            word = first.split()[0]
            if word == 'namespace':
                parts = first.split()[1]
                ns.append(('namespace', parts))
            elif word == 'section':
                ns.append(('section', first.split()[1] if len(first.split()) > 1 else ''))
            elif word == 'end':
                if ns:
                    ns.pop()
            elif word == 'open':
                flat = ' '.join(c.split())
                listed = re.match(r'^open (\S+) \(([^()]*)\)$', flat)
                if listed:
                    target, names = listed.group(1), listed.group(2).split()
                    if target in DROP_OPENS:
                        continue
                    short = target.replace('Ruliology.CellularAutomata.', '').replace('Rule30Submission.', '')
                    if short in KEPT:
                        keep = [n for n in names if n in KEPT[short]]
                        if not keep:
                            continue
                        if keep != names:
                            c = 'open ' + target + ' (' + ' '.join(keep) + ')\n'
                else:
                    assert '(' not in flat and ' in' not in flat, flat
                    names = flat.split()[1:]
                    if any(n in DROP_OPENS for n in names):
                        rest = [n for n in names if n not in DROP_OPENS]
                        if not rest:
                            continue
                        c = 'open ' + ' '.join(rest) + '\n'
            kept.append(c)
            continue
        raise SystemExit(f'unclassified chunk in {tag}: {first[:80]!r}')
    body = ''.join(kept)
    for root_ns in ns_roots:
        body = body.replace('Ruliology.CellularAutomata.' + root_ns, 'Rule30Submission.' + root_ns)
    return body


def main():
    print('''import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
import Ruliology.CellularAutomata.Rule30CenterRuns
import Ruliology.CellularAutomata.Rule30FourFronts
import Ruliology.CellularAutomata.Rule30FrontLaw
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes
import Ruliology.CellularAutomata.Rule30LeftReset
import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30Ether
import Ruliology.CellularAutomata.Rule30EtherThree
import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton

/-! Logarithmic black-run margins and coupled periodic window deficits from the western clock.
Compatibility version for the verifier's kit (5fb5915). The named kit excerpts below supply the
declarations the proof uses from nine modules that the verifier's kit predates, copied from kit
ef77d0f. The new results start in namespace Rule30Submission.Rule30BlackClockReach. -/
open Ruliology.CellularAutomata''')
    for tag, author, path, home_ns in CARRY:
        print(f'\n/- Rule30{tag} ({author}), kit {REV[:7]}, the declarations this proof uses. -/')
        print(extract(tag, path, home_ns).rstrip())
    src = open(main_src).read()
    body = src.split('@[expose] public section', 1)[1]
    for root_ns in ns_roots | {'Rule30BlackClockReach'}:
        body = body.replace('Ruliology.CellularAutomata.' + root_ns, 'Rule30Submission.' + root_ns)
    print(body.rstrip())


main()
