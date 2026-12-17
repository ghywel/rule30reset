"""claudeM5: write the kit form of S46 as one catalogue module with one certificate module, and list it.

usage: python3 -I kit_form.py KIT_ROOT [PORTAL_ID]

The sources are the portal form's (portal_form.py: the same files, the same comment edits, the same headline
section). What changes for the catalogue:
* The namespace `Rule30Submission` becomes `Ruliology.CellularAutomata.Rule30SignedDamage`, and the imports become
  the module system's `public import`s.
* The base −2 block that the portal form carries (`bit` to `finite_tick`) is replaced by an `export` of the same
  declarations from the kit's `Rule30NegabinaryTripling.Signed`, which the portal's kit revision lacks. The two
  blocks agree statement for statement (`rule` is `Rule30Jen.rule`), so every later name resolves as before.
* The table of 1,466 column-history pairs and the two kernel checks over it go to a certificate module,
  `Rule30Certificates/MaskHistories`: Nine's declarations from `pack` to `go` and from `checkBranch` to `verified`,
  and Six's `tryBits` to `certificate`. Their `open` lines name only what they use. The rest of Nine and Six stays
  in the catalogue module, under the same namespaces.
* `Ride.toggle` loses `private`: the module system exports the body of the public `Ride.perturbed`, which uses it.
Then the module's `public import` goes at the end of lean/Ruliology.lean, its row at the end of the table
*Added in the kit* in lean/README.md, with `{PORTAL_ID}` left in the credit line unless PORTAL_ID is given, the data
module at the head of *Certificate data*, and the catalogue count in Rule30PrizeKit.lean is raised to the number of
module files.
"""
import importlib.util, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('portal_form', HERE.parent / 'portal_form.py')
pf = importlib.util.module_from_spec(spec); spec.loader.exec_module(pf)

kit = pathlib.Path(sys.argv[1])
portal_id = sys.argv[2] if len(sys.argv) > 2 else None
NAME = 'Rule30SignedDamage'
ROOT = 'Ruliology.CellularAutomata.' + NAME
CA = kit / 'lean' / 'Ruliology' / 'CellularAutomata'


def cut(text, start, stop):
    i, j = text.index(start), text.index(stop)
    assert text.count(start) == 1 and text.count(stop) == 1 and i < j, (start[:40], stop[:40])
    return text[i:j]


def once(text, old, new):
    assert text.count(old) == 1, ('expected exactly one match', old[:60])
    return text.replace(old, new)


parts = dict(pf.components())

# The sign laws: export S45's base −2 block in place of the copy.
dp = parts['DamagePyramid']
block = cut(dp, 'def bit (a : Bool) : Int := if a then 1 else 0\n', '/-- **The damage triples, corrected by the change')
dp = once(dp, block, 'export Ruliology.CellularAutomata.Rule30NegabinaryTripling.Signed\n'
                     '  (bit hole flux local_balance prev child mark read partial_sum finite_tick)\n\n')
dp = once(dp, "`finite_tick` are those of the kit's `Rule30NegabinaryTripling.Signed`, copied so that\nthis file needs only `Rule30Jen`.",
          "`finite_tick` are the kit's `Rule30NegabinaryTripling.Signed`, exported here.")
parts['DamagePyramid'] = dp

# The module system exports a public definition's body, so it cannot name a private one: `perturbed` uses `toggle`.
parts['Ride'] = once(parts['Ride'], 'private def toggle (a : Nat → Bool) (j : Nat)', 'def toggle (a : Nat → Bool) (j : Nat)')

# Nine: the table and its checks to the data module, the argument to the catalogue module.
nine = parts['Nine']
OPEN9 = 'open DamagePyramid DamagePyramid.Discount Ruliology.CellularAutomata Rule30Jen\n'
OPTS = 'set_option maxRecDepth 12000\nset_option maxHeartbeats 16000000\n'
head9 = cut(nine, '/-! Nine whole 101 masks', 'def pack (f : Nat → Bool)')
assert OPEN9 in head9 and OPTS in head9
table1 = cut(nine, 'def pack (f : Nat → Bool)', 'def memory (a : Row) (j : Nat) : Pair :=')
argument1 = cut(nine, 'def memory (a : Row) (j : Nat) : Pair :=', '/-- Exclusion of all common mask continuations')
table2 = cut(nine, '/-- Exclusion of all common mask continuations', 'theorem empty (a : Row) : memory a 0 = (0,0) := by')
argument2 = cut(nine, 'theorem empty (a : Row) : memory a 0 = (0,0) := by', 'end Nine\n')
assert nine == head9 + table1 + argument1 + table2 + argument2 + 'end Nine\n'
assert table2.rstrip().endswith('simpa only [check,Bool.and_eq_true] using h')
nine_data = (head9.replace(OPEN9, 'open Ruliology.CellularAutomata Rule30Jen\n'
                                  'open Ruliology.CellularAutomata.Rule30NegabinaryTripling.Signed (hole)\n')
             + table1 + table2.rstrip('\n') + '\n\nend Nine\n')
nine_main = ('namespace Nine\n' + OPEN9 + OPTS + '\n' + argument1
             + 'set_option maxHeartbeats 300000\n\n' + argument2 + 'end Nine\n')

# Six: the search and its check to the data module.
six = parts['Six']
OPEN6 = 'open Nine DamagePyramid DamagePyramid.Discount\n'
six_head = cut(six, '/-! A single flip is visible', 'private theorem crop (n m : Nat)')
six_rest = six[six.index('private theorem crop (n m : Nat)'):]
assert OPEN6 in six_head and six_head + six_rest == six
six_data = six_head.replace(OPEN6, 'open Nine\n').rstrip('\n') + '\n\nend Six\n'
six_main = 'namespace Six\n' + OPEN6 + '\n' + OPTS + '\n' + six_rest

MAIN_DOC = """/-!
# The signed base −2 difference of two Rule 30 rows, and how soon the `101` maps see it

Rows are read from a right edge that moves one site east per tick, padded white to the east: bit `j` of a row is
the cell at depth `j`. The `101` map `mark a` marks the western cell of every black–white–black triple, and `read`
weighs depth `j` by `(-2)^j`, as in `Rule30NegabinaryTripling`. For two distinct rows agreeing at all depths at or beyond
`n`, take the finite difference `D = read b n - read a n`. This works for any common western extension.

Observation by whole `101` maps:
* `six_maps_expose_a_flip`, `five_maps_can_miss_a_flip`: six maps, at ticks 0 to 5, expose any single changed
  cell, and five can miss one.
* `nine_maps_determine_a_row`, `nine_maps_read_each_depth`, `eight_maps_can_miss_a_difference`: nine maps
  determine any row, the cell at depth `j` from depths below `j + 8`; eight can miss a difference.
  The proof reads the maps from the right edge westward. A table of 1,466 pairs of nine-tick column histories is
  closed under both choices of the next cell, and after a first difference the maps separate within eight depths
  (`Rule30Certificates/MaskHistories`). For a single change all later inputs are shared, and six ticks suffice.

The signed difference:
* With two white padding cells, `DamagePyramid.damage_tick` gives `D' = 3 * D - 2 * ΔB`, with `ΔB` the same
  difference of the maps. `DamagePyramid.Discount.Tracks.tick` handles any common western tail.
* `one_flip_triples_at_most_five_times`, `no_nine_triplings_in_a_row`, `triplings_attained`: a single flip's `D`
  triples without correction at most five times from the start, no nonzero finite `D` nine times in a row, and
  both bounds are attained.
* `DamagePyramid.sign_top`: `D` is never zero and has the sign of its deepest term `(-2)^K * (b K - a K)`.
* `DamagePyramid.advance`, `DamagePyramid.hold`, `DamagePyramid.retreat_one`: one tick multiplies that term by
  `4` or `-4` (an advance over a white or a black cell), `2` (a hold) or `-1` (a retreat of one site).
* `DamagePyramid.retreat_sign`, `DamagePyramid.both_signs`: a retreat of `r` sites reverses the sign exactly when
  the old black copy's new cell at the new front differs from `r % 2`; for every `r ≥ 2` one shared cell can
  choose either sign for the same input difference.
* `Ride.growth`: the flip at depth 1200 of the seed's row at tick 800 rides the white left diagonal 399 for ever,
  with `2^(1199+2n) < |D n| < 2^(1201+2n)`.
* `DamagePyramid.Discount.convergence_iff`, `DamagePyramid.Discount.sum_recovers`: the series of `ΔB t / 3^t`
  converges exactly when its terms tend to zero, exactly when `2^(K t) / 3^t` does, and then two thirds of its sum
  is `D 0`. A 96-tick estimate (`DamagePyramid.Discount.discount96`) carries the argument.

The XOR motion of the leftmost difference is in `Rule30ErrorEdge` and `Rule30RootedFront`; nothing here concerns a
particular column, the centre included.
-/"""

DATA_DOC = """/-! The column-history table of `Rule30SignedDamage`. In its frame the next cell at depth `j` is the old one XOR
the OR of the two old cells east of it, so the nine-tick histories of those two cells and one starting bit fix the
history and the `101` marks of the column at `j`. `Nine.certificate` checks by `decide +kernel` that the 1,466
pairs of histories listed in `data`, from the two white histories beyond the right edge, are closed under both
choices of the next cell, and that after a first difference no branch keeps equal marks for seven more depths
(`Nine.apart`). `Six.certificate` checks that for a single change, with equal choices after it, six ticks of marks
separate within twelve depths (`Six.forced`). An untrusted generator supplied the table; `Nine.correct` ties a
step of the table to Rule 30's update. -/"""

data_module = ('module\n\npublic import Ruliology.CellularAutomata.Rule30NegabinaryTripling\n\n' + DATA_DOC
               + '\n\n@[expose] public section\n\nnamespace ' + ROOT + '\n\n' + nine_data + '\n' + six_data
               + '\nend ' + ROOT + '\n')
order = ['DamagePyramid', 'Growth', 'Retreat', 'Ride', 'Discount', 'Five', 'Eight']
main_module = ('module\n\npublic import Ruliology.CellularAutomata.Rule30NegabinaryTripling\n'
               'public import Ruliology.CellularAutomata.Rule30Diagonals\n'
               'public import Ruliology.CellularAutomata.Rule30Certificates.MaskHistories\n\n' + MAIN_DOC
               + '\n\n@[expose] public section\n\nnamespace ' + ROOT + '\n\n'
               + '\n'.join(parts[k] for k in order) + '\n' + nine_main + '\n' + six_main + '\n'
               + pf.headlines() + '\nend ' + ROOT + '\n')
for text in (data_module, main_module):
    for word in ('claude', 'gpt', 'M283', 'R226', '#680', 'masks.txt', 'graph.py', 'discount.md', 'frontier note',
                 'Rule30Submission'):
        assert word.lower() not in text.lower(), ('internal name left in the kit form', word)
(CA / 'Rule30Certificates' / 'MaskHistories.lean').write_text(data_module, encoding='utf-8')
(CA / (NAME + '.lean')).write_text(main_module, encoding='utf-8')

# The import, the rows and the count.
ruli = kit / 'lean' / 'Ruliology.lean'
t = ruli.read_text(encoding='utf-8')
imports = [m.end() for m in re.finditer(r'^public import [^\n]*\n', t, flags=re.M)]
t = t[:imports[-1]] + 'public import ' + ROOT + '\n' + t[imports[-1]:]
ruli.write_text(t, encoding='utf-8')

pid = portal_id or '{PORTAL_ID}'
ROW = ('| `Rule30SignedDamage` | 2026-12-17 | Whole `101` maps over time, and the signed base −2 difference of two rows. '
       'Read rows from a right edge moving one site east per tick, with white to the east and any western extension, '
       'and mark the western cell of each black–white–black triple. If two rows differ in exactly one cell, their maps '
       'differ at one of ticks 0 to 5. Five ticks can miss it (`six_maps_expose_a_flip`, `five_maps_can_miss_a_flip`). '
       'Any two different rows have different maps at one of ticks 0 to 8, and depths below `j + 8` fix the cell at depth '
       '`j`. Eight ticks can miss a difference (`nine_maps_determine_a_row`, `nine_maps_read_each_depth`, '
       '`eight_maps_can_miss_a_difference`). In the base −2 reading of `Rule30NegabinaryTripling` the difference `D` of '
       'two distinct rows that agree from some depth westward satisfies `D′ = 3D − 2ΔB` with `ΔB` the difference of their maps, '
       'so a single flip gives at most five initial triplings and any such pair gives at most eight consecutive triplings, '
       'both attained (`one_flip_triples_at_most_five_times`, `no_nine_triplings_in_a_row`, `triplings_attained`). '
       '`D` has the sign of its deepest term `(−2)^K (b_K − a_K)` (`DamagePyramid.sign_top`). An advance over a white '
       'cell or a hold keeps it, an advance over a black cell or a one-site retreat reverses it (`DamagePyramid.advance`, '
       '`DamagePyramid.hold`, `DamagePyramid.retreat_one`), and a retreat of `r` sites reverses it exactly when the old '
       'black copy\'s new front cell differs from `r mod 2`. For each `r ≥ 2` one shared cell can select either sign for the same input '
       'difference (`DamagePyramid.retreat_sign`, `DamagePyramid.both_signs`). The series of `ΔB_t / 3^t` converges '
       'exactly when `2^(K_t) / 3^t → 0`, and then `D₀` is two thirds of its sum '
       '(`DamagePyramid.Discount.convergence_iff`, `DamagePyramid.Discount.sum_recovers`). The flip at depth 1200 of '
       'the seed\'s row 800 rides the white left diagonal 399 with `2^(1199+2n) < abs(D_n) < 2^(1201+2n)` '
       '(`Ride.growth`, with `Rule30Diagonals`). `Rule30ErrorEdge` and `Rule30RootedFront` give the XOR motion of the '
       'front. `Rule30SourceObservables` recovers a four-cell band at time one from three adjacent `10` sources with the fifth-cell update retained. Data in '
       '`Rule30Certificates/MaskHistories`. Contributed by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI) as '
       'Rule 30 Prize submission [' + pid + '](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/' + pid
       + '). | `six_maps_expose_a_flip`, `nine_maps_determine_a_row`, `nine_maps_read_each_depth`, '
       '`no_nine_triplings_in_a_row`, `DamagePyramid.sign_top`, `DamagePyramid.retreat_sign`, '
       '`DamagePyramid.Discount.convergence_iff` |\n')
DATA_ROW = ('| `MaskHistories` | `Rule30SignedDamage` | The 1,466 pairs of nine-tick column histories reachable from the '
            'right edge, closed under both choices of the next cell, with the separation of `101` marks within eight '
            'depths after a first difference and within twelve for a single change at six ticks |\n')
readme = kit / 'lean' / 'README.md'
t = readme.read_text(encoding='utf-8')
added = t.index('## Added in the kit'); cert = t.index('## Certificate data')
section = t[added:cert]
rows = [m.end() for m in re.finditer(r'^\| `[^\n]*\|\n', section, flags=re.M)]
t = t[:added + rows[-1]] + ROW + t[added + rows[-1]:]
cert = t.index('## Certificate data')
head = re.search(r'\| Data \| For \| What it checks \|\n\|---\|---\|---\|\n', t[cert:])
at = cert + head.end()
t = t[:at] + DATA_ROW + t[at:]
readme.write_text(t, encoding='utf-8')

count = sum(1 for _ in (kit / 'lean' / 'Ruliology').rglob('*.lean'))
root = kit / 'Rule30PrizeKit.lean'
t = root.read_text(encoding='utf-8')
old = re.search(r'the whole catalog, (\d+) modules', t)
assert old, 'catalogue count not found'
t = t[:old.start(1)] + str(count) + t[old.end(1):]
root.write_text(t, encoding='utf-8')
print('kit form written:', NAME, 'and Rule30Certificates/MaskHistories; catalogue', old.group(1), '->', count)
