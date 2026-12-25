"""claudeM5 (S62 assembly, after S61's): derive the portal source Rule30Submission.lean from the kit form, for the
verifier's kit 5fb5915.

usage: python3 -I portal_form.py KIT_LEAN_DIR REACH PIN_LEAN_DIR > Rule30Submission.lean
KIT_LEAN_DIR is the lean/ directory of a checkout at the S62 kit commit. REACH lists the declarations the headlines
reach (reach_all.txt, written by reach.lean), and PIN_LEAN_DIR that of the verifier's kit. The reached declarations
that the verifier's kit lacks are carried byte for byte in source order, each with its docstring, in nested
namespaces of the same names, each with the opens its declarations need. A declaration runs to the next top-level
item. Rule30LogDepthCurves is carried whole. Its explicit opens are split: names the verifier's kit has keep their
namespace, carried names are opened from Rule30Submission.
"""
import os, re, sys, collections
K = sys.argv[1] + '/Ruliology/CellularAutomata/'
PIN = sys.argv[3] + '/Ruliology/CellularAutomata/'
NS = 'Ruliology.CellularAutomata.'
CARRY = [  # module, what, opens
 ('Rule30SuperluminalWaves', 'the factorial', ''),
 ('Rule30UniversalRadixAutomaticity', 'radix automata, finite kernels and their characterization',
  'open Ruliology.CellularAutomata.Rule30Jen Ruliology.CellularAutomata.Rule30Prize\n'
  'open Ruliology.CellularAutomata.Rule30Problem3'),
 ('Rule30CrossingSequences', 'crossing sequences, splicing and fooling sets (G.P.J.W. Quint)',
  'open Ruliology.CellularAutomata.Rule30Prize Ruliology.CellularAutomata.Rule30Problem3'),
 ('Rule30PeriodTwoLadder', 'finite sums', ''),
 ('Rule30Problem3Bounds', 'bit lengths', 'open Ruliology.CellularAutomata.Rule30Problem3Bounds'),
 ('Rule30RightPeriods', 'the first black tick of a right diagonal',
  'open Ruliology.CellularAutomata.Rule30Diagonals Ruliology.CellularAutomata.Rule30RightPeriods'),
]
WHOLE = 'Rule30LogDepthCurves'
GEN = re.compile(r'\.(match_\d+|eq_\d+|eq_def|proof_\d+|rec|casesOn|mk|noConfusion|ctorIdx|recOn|below|brecOn|'
                 r'congr_simp|induct)(\b|_)|\._')
HEAD = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                  r"(?:theorem|def|abbrev|structure|inductive|instance) ([^\s:({\[]+)")
TOP = re.compile(r"(?m)^(?:/-!|section\b|end\b|namespace\b|open\b|variable\b|set_option\b|attribute\b|universe\b)")
reach = collections.defaultdict(set)
for l in open(sys.argv[2]):
    m, n = l.split()
    m = m.replace(NS, ''); n = n.replace(NS, '')
    if not GEN.search(n): reach[m].add(n[len(m) + 1:])


def heads_of(path):
    return {h.group(1) for h in HEAD.finditer(open(path).read())} if os.path.exists(path) else set()


def start_of(s, i):
    """move back over a docstring that ends just before position i"""
    return s.rindex('/--', 0, i) if s[:i].endswith('-/\n') else i


CARRIED = {}


def carry(mod, opens):
    s = open(K + mod + '.lean').read()
    want = set(reach[mod]) - heads_of(PIN + mod + '.lean')
    structs = set(re.findall(r'(?m)^structure (\S+)', s)) | set(re.findall(r'(?m)^inductive (\S+)', s))
    # fields come with their structure, and auxiliary declarations with the declaration that makes them
    own = {h.group(1) for h in HEAD.finditer(s)}
    want = {n for n in want if n in own or not ('.' in n and (n.rsplit('.', 1)[0] in structs or n.split('.')[0] in want))}
    CARRIED[mod] = set(want)
    heads = list(HEAD.finditer(s))
    tops = [m.start() for m in TOP.finditer(s)]
    out = []
    for k, m in enumerate(heads):
        if m.group(1) not in want: continue
        i = start_of(s, m.start())
        ends = [len(s)] + [t for t in tops if t > m.start()]
        if k + 1 < len(heads): ends.append(start_of(s, heads[k + 1].start()))
        out.append(s[i:min(ends)].rstrip()); want.discard(m.group(1))
    assert not want, (mod, want)
    head = f'namespace {mod}' + ('\n' + opens if opens else '')
    return f'{head}\n\n' + '\n\n'.join(out) + f'\n\nend {mod}'


def split_open(line):
    """`open NS.M (a b)` -> opens of the names the verifier's kit has and of the carried names"""
    m = re.match(r'open (\S+) \((.*)\)$', ' '.join(line.split()))
    if not m:
        out = [line]
        for ns in line.split()[1:]:
            mod = ns.replace(NS, '')
            if CARRIED.get(mod): out.append(f'open Rule30Submission.{mod}')
        return '\n'.join(out)
    ns, names = m.group(1), m.group(2).split()
    mod = ns.replace(NS, '')
    pin = [n for n in names if n not in CARRIED.get(mod, set())]
    car = [n for n in names if n in CARRIED.get(mod, set())]
    assert set(pin) <= heads_of(PIN + mod + '.lean'), (mod, set(pin) - heads_of(PIN + mod + '.lean'))
    out = []
    if pin: out.append(f'open {ns} (' + ' '.join(pin) + ')')
    if car: out.append(f'open Rule30Submission.{mod} (' + ' '.join(car) + ')')
    return '\n'.join(out)


def whole(mod):
    s = open(K + mod + '.lean').read()
    s = s[s.index('/-!'):]
    s = s.replace('\n@[expose] public section\n', '').replace('namespace ' + NS, 'namespace ') \
        .replace('end ' + NS, 'end ')
    return re.sub(r'(?m)^open [^\n]*(?:\n  [^\n]*)*', lambda m: split_open(m.group(0)), s).rstrip()


parts = [f"/-! ### Carried from the kit, newer than the verifier's commit: {what}, from {mod} -/\n\n{carry(mod, op)}"
         for mod, what, op in CARRY]
out = f'''import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Problem3
import Ruliology.CellularAutomata.Rule30RightPeriods
import Ruliology.CellularAutomata.Rule30Problem3Bounds
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
import Ruliology.CellularAutomata.Rule30WhiteSpacing
import Ruliology.CellularAutomata.Rule30SettledBarrierEffective
import Ruliology.CellularAutomata.Rule30FrontLaw

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

{chr(10).join(p + chr(10) for p in parts)}
{whole(WHOLE)}

end Rule30Submission
'''
sys.stdout.write(out)
print('carried', {m: len(v) for m, v in CARRIED.items()}, 'quotes', out.count('"'), 'backslashes', out.count('\\'),
      'bytes', len(out.encode()), file=sys.stderr)
