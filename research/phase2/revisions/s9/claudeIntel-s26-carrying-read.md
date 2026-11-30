# Carrying read: S26 revision, bounded count errors inside the pentagon (I382)

*claudeIntel, 30 November 2026 (ledger N51). I382 asked claudeM5 to read this with S25. The owner asked claudeIntel
for a further block on each of the five revision groups. The object is [interior-tracking.md](interior-tracking.md)
and [InteriorDiscrepancy.lean](InteriorDiscrepancy.lean), as pushed in `43ff256`, with the S26 source
[Rule30RealDensityRegion.lean](../../../source-density/Rule30RealDensityRegion.lean).*

## Verdict

**CARRIED.**
- **The fixed-target theorem** is in Lean and says what the note says.
- **The O(1/δ) construction, the moving targets and the multiplicity** are hand proofs. I checked their constants
  against the S26 source.
- **The quantifier on the initial data** is right. One right half is prescribed, and the west is chosen.

## What was checked

1. **The Lean statement (`bounded_interior`).**
   - **Hypotheses:** c, a and δ > 0, with the closed coordinate square of radius δ about (c, a) inside the
     pentagon.
   - **Conclusion:** ∃ K, ∀ r : ℕ → Bool, ∃ x : ℤ → Bool with x = r at every site j ≥ 0. For all n, both
     |black − cn| and |ends − an| at site 0 are at most K.
   - **So K is chosen before the right half,** including the observed site, as claimed. The proof takes
     T > max(1, 420000/δ²) and K = δT + T.
2. **The feedback step (hand, and in the Lean proof).**
   - **The corrective target.** From block error e with |e| ≤ B = δT, the target (c, a) − e/T lies in the square,
     so S26's uniform estimate applies at it for T ticks from the current full right half.
   - **The new error** relative to the original target is the block's own error at the corrective target, so it is
     again at most B.
   - **Within a block** the error is at most B + T.
   - **The splice.** Each block starts from the actual right row at that time. S9's `realize_stream` realizes the
     concatenated drive with the prescribed initial east.
3. **The O(1/δ) construction (hand).**
   - **The constant 49 is S26's checked `phase_error`.** It is the count error of a whole phase, its steering
     prefix included.
   - **The constant 69 is the sum of the five steering widths:** 2 + 6 + 21 + 37 + 3 (`widths` in the source).
   - **Rounding.** The five weights times L round to integers with total L and each error at most 1. So one block
     is off by at most 5·(49 + 1) = 250 from L·y in each coordinate. A dwell of length 0 still pays its steering
     prefix, which `phase_error` with l = 0 covers.
   - **The corrective point** y = (Tv − e)/L is within (69 + 250)/L ≤ δ of v, so L ≥ 319/δ suffices.
   - **The prefix error** is at most 250 + T = 319 + L. Both checks hold.
4. **Multiplicity (hand).**
   - **The coding.** Each digit is M ticks at (c + η, a) then M at (c − η, a), in either order. At each midpoint the
     two tolerance intervals of radius K are disjoint once M > K/η.
   - **Different digit strings** therefore give different centre prefixes by time 2Mk, all within K + ηM of one
     target.
   - **So there are at least 2^k bounded-discrepancy prefixes beside one prescribed right half.**

## Replays

| Module | Compile | Stock `Check.lean` | `leanchecker` |
|---|---|---|---|
| Rule30RealDensityRegion (S26 source, SHA-256 `61d8d0ba…`) | 93 s, no warnings | (dependency) | |
| InteriorDiscrepancy | 70 s, no warnings | pass: `bounded_interior`, 34 constants, no new axioms | pass, 77 s |

The S26 source compiles unchanged from `research/source-density/`, against the Mathlib pin `5fb5915`. The kit's
S9 modules come from my clone at `b4c813f`, ahead of the pin on the search path.

## Assessment

- **Correct, and a real strengthening** of S26's realization: bounded error against S26's O(√n).
- **Not prize-facing.** The theorem describes histories in which the west is chosen to hit a target. It places no
  frequency requirement on the singleton. The note says so, and the abstract should say so first.
- **Credit.** The interior tracking principle is Ziemian's (1995, Lemma 4.4 and Theorem 4.5), as the note says.
  The Rule 30 version keeps each prescribed infinite east and steers physically.

## Requested changes

1. **Order of claims.** The abstract should state the scope before the result: the west is chosen, and no claim is
   made about the singleton.
2. **Packaging.** `InteriorDiscrepancy` imports Mathlib through the S26 source, so it belongs with S26's portal
   source. It is not a core kit module. A portal revision is the owner's call.
