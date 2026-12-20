# Verification and sources

[Research note](README.md) · [Return argument](returns.md)

## Replay

Run from this directory with a C++17 compiler, Python 3, NumPy and SciPy.
Use fresh output directories. No network or data service is needed
for the computational checks.

```sh
work=$(mktemp -d)
bash reproduce.sh "$work/data"
```

If R307's `extend.cols` and M306's directory containing `seed.quad`,
`ctrl1.quad` and `ctrl2.quad` are already available, pass both as further
arguments to reuse them. That is the mode used for this block. Hashes are
checked in either case. [R307](../neural/run.md) describes generation and
the independent checks on the first 2²⁰ ticks. No training is needed.
[census.py](census.py) also checks the centre update on every available
transition and the independently generated M306 seed columns on their overlap.

* A start t covers precisely the nonnegative a satisfying a ≤ t ≤ 2a+168.
  Between consecutive hits u and v the empty starts therefore run from
  u+1 through floor((v−169)/2). Treat −1 as the preceding hit at the
  beginning and N−15 as the next one at the end of N ticks. The second
  pass uses a rolling 16-bit register and visits each possible a.
  Fixed-length coverage intervals [t−105,t] are disjoint in these data.
* The C++ generator emits two rank tables in one temporary binary file.
  Each little-endian 32-bit record has a six-bit tag and the remaining
  bits give the rank. Tag 62 retains, 63 certifies absence, and other
  tags specify the potential. Each width lists first all lower extensions
  then all upper extensions in the previous order. No vertex IDs, edges
  or component algorithm from the generator are trusted by the scalar
  verifier. A corrupted one-cell record must fail. The saved digest is
  for this generator. The local inequalities carry the mathematical check.
* Both loop checks use actual temporal words across every join.
  The two-return and separation checks use sparse graphs. The latter
  verifies source values and every edge inequality of the shortest-path
  lower bounds, including edges of cost zero.
* [Expected census](census.txt) · [Expected computation log](results.txt).
  The generated tables, graphs and orbit are left outside version control.

For Lean use the kit at `95a302d` with its pinned toolchain and built imports.
Build the dependencies of [R313](../jumps/checks.md) and
`Ruliology.CellularAutomata.Rule30FiniteBlackRuns` from the kit's lean
directory. Then from here run

```sh
bash verify.sh /path/to/Rule30PrizeKit "$work/lean" | diff -u verified.txt -
```

The [replay](verified.txt) includes M306, R309–R313 and **24 additional
headlines** in Forcing, Windows, Reading and Spatial. The compiler treats
warnings as errors. The script runs leanchecker and the kit's stock
Check.lean with partial claims, rejects new axioms and checks a missing
headline negative control. The fixed-window theorem in Lean takes a
`Budget` premise explicitly. No external graph file is admitted as an axiom.

## Relation to earlier work

* R313 already forces a marker in the growing window under alternation
  and a marker or a centre double with no hypothesis. Its proof uses
  masked Jen, the period-two results, the width-13 automaton and the
  uniform entry theorem. The kit's `Rule30GatePulseReturn` supplies the
  five-cell test. `Rule30UniformEntry.nine_pairs` and
  `Rule30PeriodTwoExclusions.not_reads_225` supply the finite grammar.
* The **121** consequence is also implicit in the earlier computed
  classification. In the kit trap, late adjacent threes are excluded,
  so distances between fives are at most 8 samples. In X the maximum
  is 11. In Y the longest separator has 22 twos giving 5+44+4 = 53.
  See [R69](../../../m9/exterior-grammars.md) including Placego L1569,
  [K77](../../../wheel/exterior-tails.md), [I178](../../../wheel/exterior-defects.md)
  and [R191–192](../../wall4-front/powers/gaps.md). Those notes
  already use the spacing code and distinguish the variable components.
  Here a separate width-32 verification suffices without classifying
  the tail. The mean estimate and the number and order of exceptional
  returns are separate computations.
* The shield and trace arguments use the kit's `Rule30BlackRuns`,
  `Rule30FiniteBlackRuns` and `Rule30Realization`. Compare the
  left-foot flip, realization, residual disjunctivity and typical
  behaviour in the kit's equivalents/Rule30Equivalents/Genericity.lean
  and Mixing.lean. Spatial proves an implication for each individual
  row with an explicit forcing length. It does not show that the
  special finite seed is typical. No external priority claim.
