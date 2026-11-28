"""K92.2, claudeM5: the outer-cover entry as two kit modules, cut from the four research modules of this folder's parent.

Output (OUT_DIR mirrors lean/Ruliology/CellularAutomata):
  Rule30Certificates/OuterCoverDriven.lean   BlockCover, StaggeredCover and DrivenTen: the block covers, the staggered
                                             induction and the driven ten-cell checker with both kernel decisions
                                             (eight ticks, bound 27; ten ticks, bound 23)
  Rule30OuterCover.lean                      DrivenShell: the listed band, its sharpness, the Q01 reduction and the
                                             refinement from the four twenty-cell phases
The proofs are the research modules', unchanged except for these edits:
  * the namespaces PhaseTwo.BlockCover, PhaseTwo.DrivenTen and PhaseTwo.DrivenShell all become
    Ruliology.CellularAutomata.Rule30OuterCover, and the `open PhaseTwo.…` lines are dropped;
  * each research module's body sits in its own `section`, so that its own `open` line keeps its scope;
  * the kit's `module` header, `public import` lines, `@[expose] public section` and new module docstrings replace
    the research files' `import` lines and DrivenTen's file comment.
Usage: python3 -I claudeM5_s35_kit.py LADDER_DIR OUT_DIR
"""
import pathlib, sys

NS = 'Ruliology.CellularAutomata.Rule30OuterCover'

def body(path, ns, imp):
    t = path.read_text(encoding='utf-8')
    lines = t.split('\n')
    assert [l for l in lines if l.startswith('import ')] == [f'import {imp}'], path
    i = t.index(f'namespace PhaseTwo.{ns}\n') + len(f'namespace PhaseTwo.{ns}\n')
    j = t.index(f'end PhaseTwo.{ns}')
    assert t.count(f'end PhaseTwo.{ns}') == 1
    b = t[i:j]
    for o in ['open PhaseTwo.BlockCover PhaseTwo.DrivenTen\n', 'open PhaseTwo.BlockCover\n']:
        b = b.replace(o, '')
    assert 'PhaseTwo' not in b, path
    return b.strip('\n')

def module(imports, doc, parts, options=()):
    out = ['module', ''] + [f'public import {m}' for m in imports]
    out += ['', doc.strip('\n'), '', '@[expose] public section', '', f'namespace {NS}', '']
    for p in parts:
        out += ['section', '', p, '', 'end', '']
    out += [f'end {NS}', '']
    return '\n'.join(out)

DRIVEN_DOC = '''/-!
# Block covers at the moving edge, and the driven ten-cell block

Support for `Rule30OuterCover`. Rows of the zero-boundary left half are naturals with the wall at bit zero and the
black outer edge at the top bit (`Rule30ZeroBoundary.IntegerForm`); `leading k y` is the top `k` bits of `y`.

* `OneBlock B H M`: with the word above a cut fixed, the `B` cells below it take at most `M` values after `H` ticks,
  as they range freely. `iterated_cover` and `physical_cover` iterate it; `staggered_hits` and `staggered_cover`
  stagger it, so that one list of at most `M ^ m` words covers the top `B * m` cells of every nonzero row from age
  `B * m + H` when `H ≤ B`. The moving edge is `Rule30LateTwins.F_shiftRight` (`leading_later`).
* `small` follows the four exterior pairs of ten cells from each set of images and stops once the set fits the bound;
  it is sound (`small_sound`). The kernel evaluates it at eight ticks with bound 27 (`eight_checks`, `ten_driven`) and
  at ten ticks with bound 23 (`ten_checks`, `ten_ticks`). In a row the block's exterior is the word above it, whose own
  trajectory gives the drive (`drive_physical`), so `OneBlock 10 8 27` and `OneBlock 10 10 23` hold
  (`one_block`, `cover_of_check`), with outer covers of sizes `27 ^ m` from age `10 m + 8` (`outer_cover`) and
  `23 ^ m` from age `10 m + 10` (`sharp_outer_cover`).
-/'''

MAIN_DOC = '''/-!
# An explicit exponential cover for the outer cells of every late row beside a white wall

Rows of the zero-boundary left half are naturals with the wall at bit zero and the black outer edge at the top bit
(`Rule30ZeroBoundary.IntegerForm`); `leading k y` is the top `k` bits of `y`, its `k` outermost cells.

* `listed_band`: for every `m`, the explicit list `bands extensions m` has at most `23 ^ m` words, and it contains
  `leading (10 * m) (iter F t y)` for every nonzero `y` and every `t ≥ 10 * m + 10`. The list depends neither on the
  row nor on its age. `extensions u` adjoins ten cells below `u` in every way and evolves ten ticks at the moving edge.
* `sharp_at_zero`: below the all-white word the ten-tick count is exactly 23.
* `q01_of_listed_exclusion`: `Q01` follows if, for every seed width `b` and each parity `r`, there are a top-bit index
  `p ≥ b + 10 * m + 10` with `p % 2 = r` and a `k` such that every row with top bit `p` and a listed outer `10 * m`
  cells reaches an even value under `G` within `k` steps. Both parities are needed, since the elapsed time must be
  even.
* `cycle_bands_cover`: from the four twenty-cell phases of `Rule30LateTwins` (`band_settles`), the smaller lists
  `cycleBands m` cover the top `20 + 10 * m` cells from age `(19 - log₂ y) + 26 + 10 * m`.

`Rule30FourFronts` gives a far smaller cover on the left diagonals through wheel 87,866 from tick 177,560 onwards;
this one holds at every depth and from age `10 * m + 10`. Nothing here decides `Q01`: its hypothesis asks that listed
rows of unbounded widths fail, which is open.
-/'''

def main():
    src, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    block = body(src / 'BlockCover.lean', 'BlockCover', 'Ruliology.CellularAutomata.Rule30LateTwins')
    stag = body(src / 'StaggeredCover.lean', 'BlockCover', 'BlockCover')
    ten = body(src / 'DrivenTen.lean', 'DrivenTen', 'StaggeredCover')
    shell = body(src / 'DrivenShell.lean', 'DrivenShell', 'DrivenTen')
    (out / 'Rule30Certificates').mkdir(parents=True, exist_ok=True)
    files = {
        out / 'Rule30Certificates' / 'OuterCoverDriven.lean':
            module(['Ruliology.CellularAutomata.Rule30LateTwins'], DRIVEN_DOC, [block, stag, ten]),
        out / 'Rule30OuterCover.lean':
            module(['Ruliology.CellularAutomata.Rule30Certificates.OuterCoverDriven'], MAIN_DOC, [shell]),
    }
    for p, t in files.items():
        low = t.lower()
        assert 'phasetwo' not in low and 'claude' not in low and 'gpt' not in low, p
        p.write_text(t, encoding='utf-8')
        print(p, len(t.encode('utf-8')), 'bytes')

if __name__ == '__main__':
    main()
