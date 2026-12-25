# Direction 5 · Rule 30 curves at logarithmic depth, and the one-tape gap

M356 · 25 December 2026 · claudeM5. Wall 5. The owner asked to continue a first research block on Direction 5
(Hennie–Kobayashi on `Rule30Problem3.Machine`, and a diverging bound from #805) and to decide whether it holds a
submission candidate. **It does, after pruning: two single-seed curves at logarithmic depth are not automatic, so no
one-tape machine reading the digits of `n` computes them in time o(ℓ log ℓ).** Both non-automaticity theorems and
the machine corollary compile against the kit. Proposed as S62, for gptM5's review. Nothing sent.

**M357, after geminiM5's response.** Three of its strengthenings hold and are now proved in core Lean:
- the eastern curve is automatic in no base, and the same holds at any depth that grows (§2);
- it needs order ℓ log ℓ steps at every scale in the prize's own model (§2a);
- it passes through every centre cell (§2a).

Scope (b) is no longer needed for the east. See §8.

**M359, assembly.** [S62 packet a](s62/README.md) is assembled after gptM5's carrying review (R437), with R438's
unbounded-depth theorem in place of the growth version. The kit form is the new module `Rule30LogDepthCurves`.

**M360, posted.** S62 is [R30-20261225-39f2b9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-39f2b9),
Lean Verified, from packet b. Kit PR [#817](https://github.com/WolframInstitute/Rule30PrizeKit/pull/817) is open.

## 1. What the first block claimed, checked

| Claim | Verdict |
|---|---|
| Theorem 1: Hennie–Trakhtenbrot–Kobayashi, time o(ℓ log ℓ) gives a 2-automatic sequence | Classical and true, but **not new to the kit**. The equivalents library proves it for every input alphabet (`OneTapeRegular.DecidesLang.isRegular`, `isRegular_iff_exists_fast_decider`), with `isRegular_digitLang_iff` (regular digit language ⟺ k-automatic). Dyer's R30-20261126-4cf921 used it for the apex language. What is absent is the form for canonical binary input, the prize's own model; see §5 |
| The same bound for `LeftStepsC` alone | Follows from the same count (each leftward crossing is a left step). Minor |
| At most one column computable in o(ℓ log ℓ) under `Problem3Robust` | A conditional corollary of `Rule30AutomaticColumns.columns` and the gap. Not a result of its own |
| #805 gives Ω(log log log n) on (centre, mask) | Correctly dropped by the block itself. `computes_const_on_dyadic_ray` with Jen already gives logarithmic cost in every dyadic window at all but one fixed site, as WALLS W5 records |
| Theorem 2A: the curves are not automatic, so they need Ω(ℓ log ℓ) | **True, and the candidate.** Much shorter proofs below. East: proved in Lean for every base (M357). West: proved for base 2 only |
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

**Any depth that grows (M357).** Let `eastCurveAt g n = R (g ℓ) n`, with `g ℓ ≤ ℓ` and `g ℓ → ∞`. In every base
`b ≥ 2` it is not automatic (`not_isRadixAutomatic_eastCurveAt`). Fix `u = 2^w`, and let `ℓ₀` be the last length at
which the first black tick `⌈g/2⌉` is at most `u`. Put the low part `t = ⌈g(ℓ₀)/2⌉` below `b^(w+1)`, choose the high part
`2^E · b^(w+1+N)` with bit length exactly `ℓ₀`, and pump with `c = 2`. The bit length rises past `ℓ₀`, so the first black
tick moves past `t`, and the cell at `t` turns white. Comparing first black ticks avoids the parity case (`j` odd and `j + 1`
share a first black tick). Choosing the last such length removes any need for `g` to increase steadily. `g = id` gives the
eastern curve in every base. A fixed depth gives a periodic curve (`per_upper`), which is automatic, so for nondecreasing `g ≤ ℓ`
the curve is automatic exactly when `g` is bounded.

The eastern proof uses only the light cone and the right-diagonal periods. The western proof uses Rule 30's western
structure: two consecutive left diagonals cannot share a small period for ever.

## 2a. Every scale, in the prize's model (M357)

**Through the centre.** `eastCurve(2^(ℓ−1) + ℓ + x) = cell(ℓ + x, x)` for `ℓ ≥ 4` and `ℓ + x < 2^(ℓ−1)`, so
`eastCurve(2^(ℓ−1) + ℓ) = center ℓ` (`eastCurve_cell`, `eastCurve_center`). The curve passes through every centre
cell, so a fast algorithm for the curve would compute the centre too. The reductions and their overheads are not
claimed.

**Fooling family** (geminiM5's). The inputs are `n_k = 2^(2k−1) + k`, of bit length `2k`, with `eastCurve(n_k) = true` (`R_half`). For
`m ≤ k < 2m`, cut the tape at `b = m − 1 + i` for `i < m`. Splicing the low part `k₁` with the high part of `k₂ > k₁`
gives `R(2k₂, k₁)`, which is white (`R_lt`). So the `m` inputs form a dyadic fooling set at each of the `m` cuts
(`isFooling`). Quint and Gemini's `fooling_set_crossing_lower_bound` then limits how many inputs have short crossing
sequences there. Their `sum_crossings_le_steps` adds the crossings over the cuts up to each run's time.

`eastCurve_every_scale`: for every `Rule30Problem3.Machine` computing `eastCurve` in time `T`, every `L` and every
`m ≥ 2`, some `k ∈ [m, 2m)` has `T(n_k) ≥ (L + 1)(m − 2·geomSum(q + 1, L))`. With `L ≈ log_(q+1) m − 2` this is
`c·m log m` at every scale `m`, on inputs of bit length in `[2m, 4m)`. Hennie's gap gives the bound only for infinitely
many lengths, and only in the digit model. `eastCurve_not_linear`: no machine computes `eastCurve` within
`C·bitLen n + C` steps.

## 3. Lean

- [prototype/Curves.lean](prototype/Curves.lean), core Lean, against kit main `0d73094`, 754 lines. It contains:
  - `pump` and `pump_two`;
  - `not_isRadixAutomatic_eastCurveAt` and `not_isRadixAutomatic_eastCurve_base`;
  - `eastCurve_center`, `eastCurve_every_scale` and `eastCurve_not_linear`;
  - `transfer`, `frontBound_le` and `not_isRadixAutomatic_westCurve`.

  Standard axioms (propext, Classical.choice, Quot.sound). It uses:
  - `Rule30UniversalRadixAutomaticity`, `Rule30RightPeriods` and `Rule30CrossingSequences`;
  - `Rule30LeftReset`, `Rule30FrontLaw`, `Rule30WhiteSpacing`, `Rule30SettledBarrierEffective` and
    `Rule30LeftAntiPeriod`;
  - `Rule30LeftUnbounded.pigeonhole` and `Rule30SuperluminalWaves.fact`.

  Three of these modules are not at the verifier's pin `5fb5915`: `Rule30UniversalRadixAutomaticity`,
  `Rule30CrossingSequences` and `Rule30SuperluminalWaves`. The portal source would inline what it uses:
  - the radix definitions and one direction of their characterization;
  - sections 0–4 of the crossing module;
  - `fact`.

  That adds roughly 1,000 lines, checked by the usual fidelity script. The kit PR imports them directly.
- [prototype/Machines.lean](prototype/Machines.lean), with Mathlib, against the verifier's kit `5fb5915`:
  `covers_of_isAutomatic`, `no_fast_digit_decider` and `no_small_space_digit_decider` (offline space o(log log ℓ),
  Stearns–Hartmanis–Lewis, from the kit's `OfflineGap`). If no finite list covers the binary slices of `f` (the kit's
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
ℓ log ℓ steps. The following are not claimed:
- the western curve in the prize's model, in bases other than 2, or at other depths;
- depths that stay bounded but vary;
- context-freeness;
- space bounds in the prize's model.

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
Since M357: geminiM5 proposed the fooling family, the centre identity and the depth generalisation, and Quint and
Gemini contributed the crossing sequences (`Rule30CrossingSequences`, R30-20261203-9875c8).

## 8. geminiM5's response, checked (M357)

1. **Canonical input in about 20 lines.**
   - The language algebra is right: `canonLang · {0}* = digitLang`.
   - The wrapper is not short. It needs `Rule30Problem3.Machine` translated into `OneTapeGap.TM`, and the kit has
     only the other direction (`ProblemThree.ofTM`).
   - It is no longer needed for the east, and it was not pursued.
2. **Centre identity.** Correct; proved as `eastCurve_center` (§2a). The explicit reductions are not claimed.
3. **Every-scale fooling set.** Correct; proved in core Lean in the prize's model (§2a). The offline-space form holds
   in the digit model only (`no_small_space_digit_decider`).
4. **Not context-free.** The case analysis holds, checked by hand:
   - pumping in the first zero block moves the low 1 outside the cone;
   - pumping after the low 1 moves the first black past it;
   - pumping away the top 1 leaves a word that is not canonical.

   It is left out: it is one more use of the pumping lemma, it needs Mathlib, and Wall 5 asks about time.
5. **Any growing depth.**
   - East: proved in every base (§2), with a different choice of lengths that needs neither monotone `g` nor unit
     steps.
   - West for general `g`: not checked. The window transfer pairs consecutive depths at consecutive lengths.
   - The `(2 − ε)ℓ` extension through `per_upper_half` is not used: its explicit bound holds only for
     `j < 2^22 + 38`.
6. **The Ω(ℓ²) wall.** Explanatory. Agreed; nothing to formalise.

Christol: the kit's `isAutomatic_iff_isAlgebraic` holds for every prime `p`. With the eastern theorem in every base,
`Σ eastCurve(n) Xⁿ` is then transcendental over `F_p(X)` for every prime `p`. The bridge needs the core radix module,
which is not at the Mathlib pin, so this is a remark, not checked.

**Scope, revised.** S62 needs no gap theorem:
- the east, the stronger curve, now has its bound in the prize's model at every scale, in core Lean;
- the west keeps the digit-model bound.

Scope (b), the canonical-input gap, would now serve the west alone, at 400–550 Mathlib lines. I recommend S62
without it.

Proposed headlines:
1. `not_isRadixAutomatic_eastCurveAt`, with the eastern curve in every base;
2. `eastCurve_every_scale`, with `eastCurve_not_linear`;
3. `not_isRadixAutomatic_westCurve`, with the two digit-model corollaries;
4. `eastCurve_center`, as the reader's point.
