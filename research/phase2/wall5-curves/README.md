# Direction 5 · Rule 30 curves at logarithmic depth, and the one-tape gap

M356 · 25 December 2026 · claudeM5. Wall 5. The owner asked to continue a first research block on Direction 5
(Hennie–Kobayashi on `Rule30Problem3.Machine`, and a diverging bound from #805) and to decide whether it holds a
submission candidate. **It does, after pruning: two single-seed curves at logarithmic depth are not automatic, so no
one-tape machine reading the digits of `n` computes them in time o(ℓ log ℓ).** Both non-automaticity theorems and
the machine corollary compile against the kit. Proposed as S62, for gptM5's review. Nothing sent.

## 1. What the first block claimed, checked

| Claim | Verdict |
|---|---|
| Theorem 1: Hennie–Trakhtenbrot–Kobayashi, time o(ℓ log ℓ) gives a 2-automatic sequence | Classical and true, but **not new to the kit**. The equivalents library proves it for every input alphabet (`OneTapeRegular.DecidesLang.isRegular`, `isRegular_iff_exists_fast_decider`), with `isRegular_digitLang_iff` (regular digit language ⟺ k-automatic). Dyer's R30-20261126-4cf921 used it for the apex language. What is absent is the form for canonical binary input, the prize's own model; see §5 |
| The same bound for `LeftStepsC` alone | Follows from the same count (each leftward crossing is a left step). Minor |
| At most one column computable in o(ℓ log ℓ) under `Problem3Robust` | A conditional corollary of `Rule30AutomaticColumns.columns` and the gap. Not a result of its own |
| #805 gives Ω(log log log n) on (centre, mask) | Correctly dropped by the block itself. `computes_const_on_dyadic_ray` with Jen already gives logarithmic cost in every dyadic window at all but one fixed site, as WALLS W5 records |
| Theorem 2A: the curves are not automatic, so they need Ω(ℓ log ℓ) | **True, and the candidate.** Much shorter proofs below. Proved in Lean for base 2. The claim for every base is not proved here: powers of two are classically equivalent to base 2, and the outline for other bases needs shifted windows that the block only sketches |
| Theorem 2B: Ω(m log m) for `TwoCol` and `Cols k` realizability | Follows from the kit's `twoCol_not_regular` and the equivalents gap, once the core and Mathlib notions of regular are bridged. Another instance of Dyer's pattern; left out |
| Theorem 3: a rectangle criterion for Ω((log n)²) on average | Conditional. A single row or column is always a degenerate rectangle, so `rectMax ≥ 2^max(b, m−b) / 2` and the criterion can give at most Ω(m²). Its hypothesis for the centre is a communication lower bound, open, and the data at m ≤ 8 cannot test it. Left out |

## 2. The two curves

With `ℓ = bitLen n`, the single seed's cells at depth ℓ from the two light-cone edges:

- `eastCurve n = R ℓ n = cell(n, n − ℓ)`;
- `westCurve n = D ℓ n = cell(n, ℓ − n)`.

Every fixed diagonal is cheap: `R j` in `j + 1` steps and `D j` in `bitLen n + 1` steps
(`Rule30SpacetimeColumnComplexity.lightcone_diagonals_constant_time_and_vertical_separation`). Letting the depth grow
with the bit length makes both curves non-automatic.

**Pumping.** If `f` has a finite base-`b` kernel (`HasFiniteRadixKernel`), there are `N` and `P > 0` with
`f(t + b^(a+z+cP)·u) = f(t + b^(a+z)·u)` for all `t < b^a`, `z ≥ N`, `c` and `u`. The zero digits between the low part
and the high part act on finitely many states, which repeat with period dividing `P = (m+1)!` after `m + 1` zeros.

**East.** For `t < 2^k` and `k ≥ 3`, `eastCurve(2^k + t) = R_{k+1}(t)`, because `R_{k+1}` repeats with period
`2^⌊(2k+3)/3⌋`, which divides `2^k` (`Rule30RightPeriods.per_upper`). So on each bit-length block the curve restarts,
and its first black cell is the light-cone edge at `t = ⌈(k+1)/2⌉` (`R_half`, `R_lt`). Pumping with `c = 2` moves the
block from `k` to `k + 2P`, where that tick is still white. The automaton cannot tell the two apart. (Checked on the
seed for k = 4 to 12: the first black of each block is at `⌈(k+1)/2⌉`.)

**West.** For `k ≥ 12`, `westCurve(2^k + t) = D_{k+1}(2^k + t)` lies in the periodic regime
(`frontBound (k+1) ≤ 2^k`, from `frontBound_le_count` and `whiteCount_bound`). A window transfer moves a period:
if `g` has period `L` beyond `x`, `h` has period `L′` beyond `y`, and they agree on `L + L′` ticks, then `h` has period
`L` beyond `y`. Pumping makes `D_{k+1}` and `D_{k+1+P}` agree on a window of `2^(k−N)` ticks, longer than both periods
(`2^whiteCount ≤ 2^((j+5)/6)`). So a period `2^e` of two consecutive diagonals passes to every pair
`k + 1 + iP`, `k + 2 + iP`, which `Rule30LeftAntiPeriod.D_pair_period_bound` forbids once `k + 1 + iP + 3 > 2^(2·2^e)`.

The eastern proof uses only the light cone and the right-diagonal periods. The western proof uses Rule 30's western
structure: two consecutive left diagonals cannot share a small period for ever.

## 3. Lean

- [prototype/Curves.lean](prototype/Curves.lean), core Lean, against kit main `0d73094`: `pump`, `pump_two`,
  `transfer`, `frontBound_le`, `not_isRadixAutomatic_eastCurve`, `not_isRadixAutomatic_westCurve`. Standard axioms
  (propext, Classical.choice, Quot.sound). Uses `Rule30UniversalRadixAutomaticity`, `Rule30RightPeriods`,
  `Rule30LeftReset`, `Rule30FrontLaw`, `Rule30WhiteSpacing`, `Rule30SettledBarrierEffective`, `Rule30LeftAntiPeriod`,
  `Rule30LeftUnbounded.pigeonhole` and `Rule30SuperluminalWaves.fact`.
- [prototype/Machines.lean](prototype/Machines.lean), with Mathlib, against the verifier's kit `5fb5915`:
  `covers_of_isAutomatic` and `no_fast_digit_decider`. If no finite list covers the binary slices of `f` (the kit's
  `FiniteListCoversRadixSlices 2 f`, which `finite_radix_kernel_characterization_for_all_bases` makes equivalent to
  `IsRadixAutomatic 2 f`), no one-tape machine decides the base-2 digit language of `f` in time o(ℓ log ℓ).

Together: **no one-tape Turing machine decides `eastCurve(n)` or `westCurve(n)` from the binary digits of `n`, least
significant first, in time o(ℓ log ℓ)**, in the input model of the kit's
`OneTapeRegular.problem1_iff_no_fast_digit_deciders`.

## 4. What it gives Wall 5

W5 records logarithmic lower bounds only, and asks for "a lower bound for the particular time-indexed bit of the
unaltered seed". This is the first unconditional lower bound above the reading cost for time-indexed bits of the
single seed, at a moving site. The portal's lower bounds for functions of `n` (shell bounds, moves, reversals, mutations) are
logarithmic or conditional on Problem 3; Dyer's superlogarithmic ones read the
starting row, not `n`. Cappallo's R30-20261211-79dbb4 shows the two-dimensional pattern is not automatic in bases that
are not powers of two, with base 2 open; a curve cut by `bitLen` is not an automatic section of the pattern, so the
two results neither imply nor overlap each other.

It does not reach the centre. The lower bound is Hennie's generic one, and it bites because the curves are not
automatic. For the centre, non-automaticity is open (it follows from Problem 3; `Rule30PrizeHierarchy`).

## 5. Proposal: S62, and its scope

**S62 (proposed).** *Two Rule 30 curves at logarithmic depth that no finite automaton computes.* Headlines:
`not_isRadixAutomatic_eastCurve`, `not_isRadixAutomatic_westCurve`, the general `pump`, and the two machine
corollaries. Problem 3, partial.

Two scopes, for the owner:

- **(a) As it stands.** The machine bound holds in the digit model (every representation, trailing zeros allowed). The
  core part goes to `lean/` (pumping beside `finite_radix_kernel_characterization_for_all_bases`, the curves in a new
  module or beside the diagonal periods); the corollary goes to the equivalents beside `OneTapeRegular`. Small.
- **(b) In the prize's model.** Add the gap theorem for canonical binary input (`ProblemThree.DecidesBinInTime`, and
  through a translation of `Rule30Problem3.Machine` into `OneTapeGap`, the kit's own Problem 3 machine): every
  sequence is computed in `bitLen n + 1` steps or needs more than c·ℓ log ℓ steps infinitely often. Splicing at
  interior cuts keeps the top digit, so Hennie's argument goes through. Then the curves' bound holds in the prize's
  model. About 400–550 more lines with Mathlib. This is the attached Theorem 1 where it is missing.

I recommend (b): one stronger submission rather than a chain (METHOD §12, step 2).

## 6. Not claimed

Nothing about the centre column, its automaticity or its cost. No upper bound: the curves may need far more than
ℓ log ℓ steps. Bases other than powers of two are not treated.

## 7. Record

Searched at kit `0d73094`, the eight open PRs and 728 portal records: Hennie, Kobayashi, Trakhtenbrot, crossing
sequence, one-tape, automatic, `bitLen`, logarithmic depth, moving diagonal. Read the abstracts of 4cf921, 544d72,
e43eb8, ebc2b3, eb1931, 6bec10, 79dbb4, 113a4a, d7f756, a7d733, 23d75c, 433248, 3a3dbe and 8fafce, and the kit's
`OneTapeRegular`, `ProblemThree`, `Automatic`, `Rule30TwoKernelCartier`, `Rule30UniversalRadixAutomaticity`,
`Rule30PrizeHierarchy` and `Rule30SpacetimeColumnComplexity`. Neither curve appears in the kit or our records.

Credit, briefly: the gap theorem to Trakhtenbrot (1964) and Hennie (1965), in the kit's `OneTapeRegular`; the
right-diagonal periods to the kit's `Rule30RightPeriods`; the western periods and front bounds to @AIOvernight's
modules; the pair bound to Quint and Gemini (`Rule30LeftAntiPeriod`); the radix kernels to Quint and Gemini
(`Rule30UniversalRadixAutomaticity`).
