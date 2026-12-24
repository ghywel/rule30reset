"""claudeM5 (S57 assembly): derive the portal source Rule30Submission.lean for the verifier's kit pin.

usage: python3 -I portal_form.py KIT_CLONE Rule30ClockReach.lean carry-base.txt > Rule30Submission.lean
  KIT_CLONE              any clone of the kit holding commit a7c9e3c (only its git objects are read)
  Rule30ClockReach.lean  the kit form beside this script (kit/kit_form.py)
  carry-base.txt         the reached declarations of the seven modules (reach.lean, M334)

The verifier builds against kit 5fb5915, which lacks seven modules the proof uses. Every other kit constant the
proof reaches is identical at the pin (reach.lean, M334). From each missing module this keeps, byte for byte from
kit a7c9e3c, the declarations the proof reaches (CARRY_BASE.txt, one full name per line) and every structural
command (namespace, section, end, open, variable, set_option), in a nested namespace Rule30Submission.Rule30<Name>.
Module headers, module docstrings, comments and unreached declarations are dropped; an `open` of a module that is
not carried is dropped, and an `open NS (names)` keeps only the carried names. The main module follows unchanged
apart from its header, its module docstring and its namespace.
"""
import re
import subprocess
import sys

MAIN = 'a7c9e3c2abf587963a2071b96ed341c307872d0f'
CARRY = [  # dependency order
    ('ErrorEdge', 'Herbert and collaborators'),
    ('EdgeLocation', 'Cappallo'),
    ('RootedWhiteReturns', 'Herbert and collaborators'),
    ('RecurrentStrip', 'Herbert and collaborators'),
    ('RelaxedWindows', 'Herbert and collaborators'),
    ('DoublingLanes', 'Quint and Gemini'),
    ('FirstLossBounds', 'Quint and Gemini'),
]
# Missing at the pin, imported by the carried modules, but no constant of theirs is reached.
UNCARRIED = ['ThreePhaseReturn', 'EveryKStatement', 'EveryKCascade', 'EveryKInverse', 'BinaryLimits',
             'ResetCompactness', 'EveryKLine']
EXTRA = {}  # module -> extra full names found necessary when compiling (e.g. simp lemmas named but unused)
DROP_OPENS = {p + 'Rule30' + m for m in UNCARRIED for p in ('', 'Ruliology.CellularAutomata.')}
KEPT = {}  # carried module -> names kept, relative to its namespace

kit, main_src, base_file = sys.argv[1:4]


def strip_aux(n):
    parts = n.split('.')
    while len(parts) > 1 and (parts[-1].startswith('_') or parts[-1].isdigit()):
        parts.pop()
    return '.'.join(parts)


needed = {strip_aux(l.strip()) for l in open(base_file) if l.strip()}
carried = {m for m, _ in CARRY}

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*'
                  r'(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom|example)\b\s*([^\s(:{\[]*)')
CONTEXT = re.compile(r'^(namespace|end|section|open|variable|universe|set_option|noncomputable section|attribute)\b')


def show(name):
    path = 'lean/Ruliology/CellularAutomata/Rule30' + name + '.lean'
    return subprocess.check_output(['git', '-C', kit, 'show', MAIN + ':' + path], text=True)


def chunks(text):
    """Split at column-0 lines outside block comments. Each chunk is (first line, text)."""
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


def extract(name):
    text = show(name)
    ns = []  # stack of ('namespace', parts) or ('section', name)
    kept, pending = [], []  # pending: docstrings, attribute lines and `... in` prefixes of the next declaration
    full_prefix = lambda: '.'.join(p for kind, part in ns if kind == 'namespace' for p in [part])
    home = 'Ruliology.CellularAutomata.Rule30' + name + '.'
    KEPT[name] = set()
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
            want = full in needed or full in EXTRA.get(name, ())
            if not want and decl:
                # a structure or inductive whose field or constructor is reached
                want = any(n.startswith(full + '.') for n in needed)
            if want:
                kept.extend(pending)
                kept.append(c)
                if full.startswith(home):
                    KEPT[name].add(full[len(home):])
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
                    if short.startswith('Rule30') and short[6:] in KEPT:
                        keep = [n for n in names if n in KEPT[short[6:]]]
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
        raise SystemExit(f'unclassified chunk in Rule30{name}: {first[:80]!r}')
    body = ''.join(kept)
    for other in carried:
        body = body.replace('Ruliology.CellularAutomata.Rule30' + other, 'Rule30Submission.Rule30' + other)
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

/-! How far the settled western edge reaches into a white run. Compatibility version for the
verifier's kit. The named kit excerpts below supply the declarations the proof uses from seven
modules that the verifier's kit predates, copied from kit a7c9e3c. The new results start in
namespace Rule30Submission.Rule30ClockReach. -/
open Ruliology.CellularAutomata''')
    for name, author in CARRY:
        print(f'\n/- Rule30{name} ({author}), kit {MAIN[:7]}, the declarations this proof uses. -/')
        print(extract(name).rstrip())
    src = open(main_src).read()
    body = src.split('@[expose] public section', 1)[1]
    for other in carried | {'ClockReach'}:
        body = body.replace('Ruliology.CellularAutomata.Rule30' + other, 'Rule30Submission.Rule30' + other)
    print(body.rstrip())


main()
