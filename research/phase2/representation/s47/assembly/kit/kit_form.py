"""claudeM5: write the kit form of S47 as one catalogue module, Rule30WesternReferences, and list it.

usage: python3 -I kit_form.py KIT_ROOT [PORTAL_ID]

The sources are the portal form's twenty local files (centre-split), in the same order, each in its own section.
What changes for the catalogue:
* The five kit modules that the portal form carries are imported instead. The module imports
  `Rule30UniformEntry`, `Rule30GateClocks`, `Rule30Jen` and `Rule30Prize` directly, as the module system's
  `public import`s, as a maintainer advised on S46's pull request.
* The internal namespace prefix `SplitForecast` is dropped. Everything sits in
  `Ruliology.CellularAutomata.Rule30WesternReferences`, so the portal's
  `Rule30Submission.SplitForecast.Visibility.visible_iff` is the catalogue's
  `Rule30WesternReferences.Visibility.visible_iff`.
* The two selective opens of `Rule30GateClocks` name the namespace in full. Inside `Ruliology.CellularAutomata` the
  short name resolves both through the enclosing namespace and through `open Ruliology.CellularAutomata`, and the
  opened names then count as ambiguous.
* `private` is removed from the definitions listed in UNPRIVATE: the module system exports the bodies of public
  definitions, which cannot name private ones.
* The kit keeps one copy of each definition (a maintainer, on the pull request). The predicate `Rule` is the kit's
  `Rule30CoincidentForks.IsR30`, opened once by its full name, and `Visibility`'s private `evolve` is
  `Rule30Realization.evol`. Both state the same update through `Rule30Jen.rule`, so they agree with the
  portal's definitions after `rule` unfolds; the proof repairs this needs are listed in REPAIRS.
Then the module's `public import` goes at the end of lean/Ruliology.lean, its row at the end of the table
*Added in the kit* in lean/README.md, with `{PORTAL_ID}` left in the credit line unless PORTAL_ID is given, and the
catalogue count in Rule30PrizeKit.lean is raised to the number of module files.
"""
import pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
SPLIT = HERE.parent.parent.parent / 'centre-split'
kit = pathlib.Path(sys.argv[1])
portal_id = sys.argv[2] if len(sys.argv) > 2 else None
NAME = 'Rule30WesternReferences'
ROOT = 'Ruliology.CellularAutomata.' + NAME
CA = kit / 'lean' / 'Ruliology' / 'CellularAutomata'
ORDER = ('Boundary Runs Recurrent Stripe ShieldWord Visibility Continuation Families Code Rhythm GapBudget '
         'GapTransfer Limits TailCover RecurrentSeed SeedFamilies SeedBudget SeedLimits CodeClock ShortPeriods').split()
KIT_IMPORTS = ['Rule30Prize', 'Rule30Jen', 'Rule30GateClocks', 'Rule30UniformEntry', 'Rule30CoincidentForks',
               'Rule30Realization']
PORTAL_IMPORTS = KIT_IMPORTS[:4]
RULE_DEF = 'def Rule (x : Film) : Prop :=\n  ∀ t i, x (t+1) i = (x t (i-1) ^^ (x t i || x t (i+1)))\n\n'
EVOLVE_DEF = ('private def evolve (r : Int → Bool) : Film\n  | 0 => r\n'
              '  | t+1 => fun i => evolve r t (i-1) ^^ (evolve r t i || evolve r t (i+1))\n\n')
SHARED_OPEN = 'open Ruliology.CellularAutomata.Rule30CoincidentForks (IsR30)\n\n'
ISR30_IFF = ('/-- The kit\'s `Rule30CoincidentForks.IsR30`, with Rule 30 written out. -/\n'
             'theorem isR30_iff {x : Film} :\n'
             '    IsR30 x ↔ ∀ t i, x (t+1) i = (x t (i-1) ^^ (x t i || x t (i+1))) := Iff.rfl\n\n')
RULE_USES = 98
EVOLVE_USES = 7
# Proof repairs for `IsR30`, file -> [(old, new, count)]. A rewrite with a rule hypothesis now leaves
# `rule a b c`; `isR30_iff.1 hx` rewrites to the written-out form, as the portal's `Rule` did.
REPAIRS = {
    'Boundary': [
        ('rw [hx, west, ih i hi',
         'rw [isR30_iff.1 hx, west, ih i hi', 1),
        ('rw [hx, show (1:Int)-1 = 0 by rfl,',
         'rw [isR30_iff.1 hx, show (1:Int)-1 = 0 by rfl,', 1),
        ('rw [hx]\n',
         'rw [isR30_iff.1 hx]\n', 1),
    ],
    'Runs': [
        ('rw [hx,hy,prev (i-1)',
         'rw [isR30_iff.1 hx,isR30_iff.1 hy,prev (i-1)', 1),
        ('rw [hx,hx]',
         'rw [isR30_iff.1 hx,isR30_iff.1 hx]', 1),
    ],
    'Stripe': [
        ('rw [h,hx]',
         'rw [h,isR30_iff.1 hx]', 1),
        ('rw [hx (t+8), hx (t+8),',
         'rw [isR30_iff.1 hx (t+8), isR30_iff.1 hx (t+8),', 1),
        ('rw [hx, show i-(j:Int)-1=i-↑(j+1) by omega,',
         'rw [isR30_iff.1 hx, show i-(j:Int)-1=i-↑(j+1) by omega,', 1),
    ],
    'ShieldWord': [
        ('rw [hx,show -1-(j:Int)-1 = -1-↑(j+1) by omega,ih (j+1)',
         'rw [isR30_iff.1 hx,show -1-(j:Int)-1 = -1-↑(j+1) by omega,ih (j+1)', 1),
        ('rw [hx,hy,show -1-(j:Int)-1 = -1-↑(j+1) by omega',
         'rw [isR30_iff.1 hx,isR30_iff.1 hy,show -1-(j:Int)-1 = -1-↑(j+1) by omega', 2),
    ],
    'Visibility': [
        ('rw [gate,gate,hx d 1,',
         'rw [gate,gate,isR30_iff.1 hx d 1,', 1),
        ('rw [hx,hz,s (i-1)',
         'rw [isR30_iff.1 hx,isR30_iff.1 hz,s (i-1)', 1),
        ('by omega,hx,hz,\n',
         'by omega,isR30_iff.1 hx,isR30_iff.1 hz,\n', 1),
        ('rw [show u = d+1 by omega,hx,hz,',
         'rw [show u = d+1 by omega,isR30_iff.1 hx,isR30_iff.1 hz,', 1),
        ('rw [hx,hz,ww (',
         'rw [isR30_iff.1 hx,isR30_iff.1 hz,ww (', 2),
        ('rw [hz,hy.2.1 t ht i',
         'rw [isR30_iff.1 hz,hy.2.1 t ht i', 1),
    ],
    'Continuation': [
        ('private theorem extRule : IsR30 (extend x y) := by\n  intro t i\n',
         'private theorem extRule : IsR30 (extend x y) := by\n  rw [isR30_iff]\n  intro t i\n', 1),
        ('rw [extRule,hy.2.1 t ht i',
         'rw [isR30_iff.1 extRule,hy.2.1 t ht i', 1),
    ],
    'Code': [
        ('← Nat.add_assoc,hx,hy,',
         '← Nat.add_assoc,isR30_iff.1 hx,isR30_iff.1 hy,', 2),
        ('rw [hx,hy,show (0:Int)+1=1 by decide,g] at eq',
         'rw [isR30_iff.1 hx,isR30_iff.1 hy,show (0:Int)+1=1 by decide,g] at eq', 1),
    ],
    'Rhythm': [
        ('rw [hx, show -1-↑(K+1-t)-(1:Int) = -1-↑(K+2-t) by omega,',
         'rw [isR30_iff.1 hx, show -1-↑(K+1-t)-(1:Int) = -1-↑(K+2-t) by omega,', 1),
    ],
    'GapBudget': [
        ('rw [rx, ry, right,',
         'rw [isR30_iff.1 rx, isR30_iff.1 ry, right,', 1),
    ],
    'CodeClock': [
        ('rw [hx,show -1-↑(K-(t+1)+j)-(1:Int) = -1-↑(K-t+j) by omega,prev,',
         'rw [isR30_iff.1 hx,show -1-↑(K-(t+1)+j)-(1:Int) = -1-↑(K-t+j) by omega,prev,', 1),
    ],
}
uses = {}
UNPRIVATE = {'CodeClock': ['private def phase (K : Nat)']}
QUALIFY = {'CodeClock': 1, 'ShortPeriods': 1}


def body(name):
    out = []
    for line in (SPLIT / (name + '.lean')).read_text(encoding='utf-8').splitlines():
        m = re.match(r'^import (\S+)$', line)
        if m:
            mod = m[1]
            assert mod in ORDER or mod == 'Init' or mod in ['Ruliology.CellularAutomata.' + k for k in PORTAL_IMPORTS], mod
            continue
        if line in ('namespace SplitForecast', 'end SplitForecast'):
            continue
        line = re.sub(r'^(namespace|end) SplitForecast\.', r'\1 ', line)
        assert 'SplitForecast' not in line, (name, line)
        out.append(line)
    text = '\n'.join(out).strip() + '\n'
    if name in QUALIFY:
        assert text.count('\nopen Rule30GateClocks (') == QUALIFY[name], name
        text = text.replace('\nopen Rule30GateClocks (', '\nopen Ruliology.CellularAutomata.Rule30GateClocks (')
    for old in UNPRIVATE.get(name, []):
        assert text.count(old) == 1, (name, old)
        text = text.replace(old, old.replace('private ', '', 1))
    if name == 'Boundary':
        assert text.count(RULE_DEF) == 1, 'Rule definition'
        text = text.replace(RULE_DEF, ISR30_IFF)
    if name == 'Visibility':
        assert text.count(EVOLVE_DEF) == 1, 'evolve definition'
        text = text.replace(EVOLVE_DEF, '')
        text, n = re.subn(r'\bevolve\b', 'Rule30Realization.evol', text)
        assert n == EVOLVE_USES, ('evolve uses', n)
    text, uses[name] = re.subn(r'\bRule\b(?!\s*30)', 'IsR30', text)
    for old, new, k in REPAIRS.get(name, []):
        assert text.count(old) == k, (name, old, text.count(old))
        text = text.replace(old, new)
    return 'section\n\n' + text + '\nend\n'


MAIN_DOC = """/-!
# Lowry's marks for arbitrary western words

Read the single seed's west outwards from site −1: depth `j` is site `−(j+1)`. A row departs from a fixed
infinite western word `R` at depth `d` when its first `d` western cells agree with `R` and the next one differs.
With a common centre input, the difference reaches site −1 at tick `d` and can affect
the centre at tick `d+1`. `Rule30MarkedGaps`
(`problem1_of_marks`) is the case of the all-white word with a black centre at arrival.

* `SeedFamilies.problem1_of_black`, `SeedFamilies.problem1_of_visible`, `SeedFamilies.problem1_of_batches`: for any
  fixed reference, departures at unbounded depths arriving at a black centre, or at a white centre that passes the
  local test, give Problem 1. Arbitrarily large finite batches of ages, split pairwise at visible first differences,
  also suffice without a common reference.
* `Visibility.visible_iff`, `Visibility.forever`: the local test on the earlier readings is exact. When it fails, an unrestricted row first differs in the west at that depth and has the same entire centre future. Its west is recovered column by
  column as in `Rule30Realization.column_realizable_unique`, here with a prescribed first difference.
  `Visibility.stripe_visible`: departures from `1010…` at depth `d ≥ 9` arrive white and are visible.
* `Recurrent.small_iff_tail_period`: for a radius-one rule that may vary by site, with a free boundary, a finite list
  covers all late prefixes exactly when one period holds at every sufficiently deep site. This is the window
  argument in Kopra's Theorem 4.7 (published version, see `Rule30Equivalents.LimitPoints`), with a common period and the
  converse. With Jen's theorem it replaces the late forks of `Rule30LateForks` as the input below.
* `Recurrent.recurrent_residue`, `SeedLimits.recurring_siblings`: in every residue class of ages, one reference has
  departures at unbounded depths, each recurring after every age cutoff with one arrival colour, and the departing
  limit words can be followed to every width.
* `SeedFamilies.hidden_in_every_phase`, `SeedLimits.one_arrival_phase`: under
  an eventual period, each launch phase has a branch of hidden splits at white arrivals with opposite
  eastern neighbours. One arrival phase hides splits at every depth. The pairs may vary with depth.
* `Stripe.read_next`, `Stripe.prescribe`, `Stripe.read_visible`, `Stripe.three_bits`, `Stripe.code_repeats`: after
  `K ≥ 7m+2` alternating western cells, black first, the next `1 ≤ h < 4m` western cells and the centre readings at
  ticks `K+1` to `K+h` determine each other, whatever the centre and the east. The shield is that of
  `Rule30BlackRuns` and `Rule30StripeWall`, and the stripe's first defect moves as in `Rule30ZeroBoundaryStripe`.
* `CodeClock.least_period`, `CodeClock.half_rate`, `CodeClock.lower`: the code repeats in `K` exactly at the common
  periods of the odd right-edge words of width `h+2`, with the bounds of `Rule30GateClocks` and
  `Rule30RecordCharge`. The doubling is the departure clock of `Rule30ThirdDeparture` and `Rule30DepartureClock`,
  read at the centre.
* `SeedBudget.no_alternation`: four western prefixes departing at `d`, `d+2` and `d+4` and matching through `d+5`,
  for some `d ≥ 14`, at arbitrarily late ages, exclude an eventually alternating centre, by `Rule30UniformEntry`.

Compare `Rule30CoincidentForks`, `Rule30MaskedForkRate` and `Rule30DrivenRightCode`. Spacetime arrays obey Rule 30
in the sense of `Rule30CoincidentForks.IsR30`, and rows evolve by `Rule30Realization.evol`. None of these statements
settles a prize problem.
-/"""

main_module = ('module\n\n' + ''.join(f'public import Ruliology.CellularAutomata.{m}\n' for m in KIT_IMPORTS) + '\n'
               + MAIN_DOC + '\n\n@[expose] public section\n\nnamespace ' + ROOT + '\n\n' + SHARED_OPEN
               + '\n'.join(body(n) for n in ORDER) + '\nend ' + ROOT + '\n')
assert sum(uses.values()) == RULE_USES, ('Rule uses', uses)
for word in ('claude', 'gpt', 'R23', 'R24', 'M28', 'SplitForecast', 'Rule30Submission', '.py', '.md', 'census'):
    assert word.lower() not in main_module.lower(), ('internal name left in the kit form', word)
(CA / (NAME + '.lean')).write_text(main_module, encoding='utf-8')

ruli = kit / 'lean' / 'Ruliology.lean'
t = ruli.read_text(encoding='utf-8')
imports = [m.end() for m in re.finditer(r'^public import [^\n]*\n', t, flags=re.M)]
t = t[:imports[-1]] + 'public import ' + ROOT + '\n' + t[imports[-1]:]
ruli.write_text(t, encoding='utf-8')

pid = portal_id or '{PORTAL_ID}'
ROW = ('| `Rule30WesternReferences` | 2026-12-17 | Lowry\'s marks for any western word. Read the seed\'s west '
       'outwards from site −1; a row departs from a fixed word `R` at depth `d` when its first `d` western cells agree '
       'with `R` and the next differs. For any `R`, departures at unbounded depths arriving at a black centre, or at '
       'a white centre that passes an exact local test, give Problem 1, as do arbitrarily large batches split pairwise at visible '
       'first differences (`SeedFamilies.problem1_of_black`, `SeedFamilies.problem1_of_visible`, '
       '`SeedFamilies.problem1_of_batches`, `Visibility.visible_iff`). In every residue class of '
       'ages one reference has departures at unbounded depths, each recurring after every cutoff with one arrival '
       'colour (`Recurrent.recurrent_residue`, `SeedLimits.recurring_siblings`, from Jen via '
       '`Recurrent.small_iff_tail_period`); under an eventual period one white arrival phase hides splits at every '
       'depth (`SeedLimits.one_arrival_phase`). After `K ≥ 7m+2` alternating western cells, black first, the next '
       '`1 ≤ h < 4m` western cells and the centre readings at ticks `K+1` to `K+h` determine each other, whatever the '
       'centre and east (`Stripe.read_next`, `Stripe.prescribe`), and this code repeats in `K` '
       'exactly at the common periods of the odd right-edge words of width `h+2` (`CodeClock.least_period`, '
       '`CodeClock.lower`). Four western prefixes departing at `d`, `d+2` and `d+4` and matching through `d+5`, '
       '`d ≥ 14`, at arbitrarily late ages exclude an eventually alternating centre (`SeedBudget.no_alternation`). '
       'Contributed by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI) as Rule 30 Prize submission [' + pid
       + '](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/' + pid + '). | '
       '`SeedFamilies.problem1_of_black`, `Visibility.visible_iff`, `Recurrent.recurrent_residue`, '
       '`SeedLimits.one_arrival_phase`, `Stripe.read_next`, `CodeClock.least_period`, `SeedBudget.no_alternation` |\n')
assert '|' not in ROW[2:-2].replace(' | ', '\x00').replace('\x00', ''), 'a pipe inside a cell'
readme = kit / 'lean' / 'README.md'
t = readme.read_text(encoding='utf-8')
added = t.index('## Added in the kit')
cert = t.index('## Certificate data')
section = t[added:cert]
rows = [m.end() for m in re.finditer(r'^\| `[^\n]*\|\n', section, flags=re.M)]
t = t[:added + rows[-1]] + ROW + t[added + rows[-1]:]
readme.write_text(t, encoding='utf-8')

count = sum(1 for _ in (kit / 'lean' / 'Ruliology').rglob('*.lean'))
root = kit / 'Rule30PrizeKit.lean'
t = root.read_text(encoding='utf-8')
old = re.search(r'the whole catalog, (\d+) modules', t)
assert old, 'catalogue count not found'
t = t[:old.start(1)] + str(count) + t[old.end(1):]
root.write_text(t, encoding='utf-8')
print('kit form written:', NAME, '; row', len(ROW.rstrip('\n')), 'characters; catalogue', old.group(1), '->', count)
