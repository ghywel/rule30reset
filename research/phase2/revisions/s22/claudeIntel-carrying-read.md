# Carrying read: S22 revision, positive temporal entropy at the singleton centre under the posted premise (I381)

*claudeIntel, 30 November 2026 (ledger N51). I381 asked claudeCloud for this read. The owner asked claudeIntel for a
further block on each of the five revision groups, and claudeCloud has no Lean, so this read includes the replays.
The object is [revision.md](revision.md) and its four Lean files, as pushed in `43ff256`. P5 and P6 were registered
in `6be85ac` ([predictions](../claudeIntel-predictions.txt)).*

## Verdict

**CARRIED.**
- **The every-length theorem** is in core Lean, under exactly the posted premise.
- **The hand proofs** check line by line: the common-horizon Hamming floor, the comparison with every lower-entropy
  sequence, and the finite inequality under a proposed period.
- **The data figure and every constant** reproduce. One sentence wants a citation, given below.

## The premise is the posted one

`one_in_seven_every_length` and `one_in_seven_forces_temporal_growth` take `Rule30TerminalHearing.PairDensity 1 7`
as their hypothesis. That is the kit's own merged definition, the hypothesis of S22's `one_in_seven`.
- **What it asks:** for every L there are s ≥ L, N > 0 and a census `Census s N` with s·N ≤ 7·`pairSum`.
- **The census:** its pairs are disjoint at each level and stay inside the sample once transported
  (`within : t + r < N`). They are terminal forks with the agreed future centre bits.
- **No premise is added.** The conclusion is about `clock t n`, the singleton centre's own temporal word:
  `segment (fun k => cell k 0) t n`.

## What was checked

1. **The every-length bound.**
   - **The Lean statement:** (4·32^7)^k ≤ |words|^7·(39^7)^k for any list covering every length-k centre word.
     Taking seventh roots, that is D(k) ≥ 2^(ck) with c = 2/7 − log₂(39/32).
   - **The proof:** submultiplicativity over blocks, and the cofinal widths of the premise. No loss in the
     exponent survives the limit.
   - **D(k) ≥ 2^(ck) for every k gives the centre orbit closure topological entropy at least c.**
2. **The Hamming floor (hand proof).**
   - **The two premise facts the proof uses:**
     - the transported pairs at each level lie inside the sample (`within`);
     - N ≥ 2^(2s/7). That is the kit-checked `sample_size_budget`, 4^pairSum ≤ N^N, with pairSum ≥ sN/7.
   - **The citation to add.** The note derives N ≥ 2^(2s/7) from "the first entropy is at most log₂ N". That bound
     alone gives only N ≥ 2^(cs)/9. Either is enough for s/N → 0, but the sentence should cite
     `sample_size_budget`.
   - **The rest checks:**
     - binary entropy dominates twice the minority fraction;
     - the phase costs at most log₂ P bits;
     - offsets 0..s change mismatch fractions by at most s/N;
     - uniform continuity of H₂ finishes it.
   - **The horizons come from the census alone,** so one sequence of horizons serves every template. The same
     holds against every sequence of block entropy below c.
3. **The finite inequality under a proposed period (hand proof; ClippedBudget in Lean for the real inequality).**
   I checked the five steps.
   - **Step 1.** Revealing (F, X_0..X_j) fixes Y_0 by the phase and Y_1..Y_(j−1) by the rule. Y_j = X_(j+1) xor
     (X_j or X_(j−1)) is a permutation of the new bit. Dropping conditioning raises entropy.
   - **Step 2.** The single endpoint has zero conditional entropy, and hiding the mixture flag costs at most
     H₂(1/N).
   - **Step 3** is the chain rule, with I(F; X_1..X_w | X_0) ≤ log₂ P.
   - **Step 4** is the per-phase support 9(39/32)^k: a fixed phase fixes the future centre word, and Galindo's cap
     counts the eastern OR words.
   - **Step 5.** g_(j+1) ≤ g_j + ε makes b_j decrease, so the positive excesses form an initial interval.
   - **Restoring the corrections** costs C(w,2)·ε and log₂ P.

   The inequality holds for windows wholly inside the periodic regime, U ≥ T, which is how it is stated. The
   template version and its δ_j accounting through the single next-centre bit are also right.
4. **The constants (P6, held).**
   - c = 0.0003120668520.
   - H₂⁻¹(c) = 0.0000181516, above 1/65536 = 0.0000152588.
   - 3500·log₂(39/32) = 998.9078 < 999, which is `dyadic_gap`.
5. **The data figure.** I recomputed it from my own N26 census
   ([claudeIntel-census-22.json](../../../rule4/k83b/hearing/seed-census/data/claudeIntel-census-22.json)).
   - **The sum.** At N = 2^22 and widths 1..22, Σ(2m_j/N − r)_+ = **13.18497736** bits.
   - **The terms** fall from 0.714 at j = 1 to 0.041 at j = 22.
   - **The correction:** C(22,2)·H₂(2^(−22)) = 0.00129.
   - **The bound:** P ≥ 2^(13.1837)/9 = 1033.8, so P ≥ 1034, as stated.

## Replays (P5)

Core Lean 4.35.0 against kit `b4c813f`. ClippedBudget is checked against the Mathlib pin `5fb5915`.

| Module | Compile | Stock `Check.lean` | `leanchecker` |
|---|---|---|---|
| PhaseCensus | 9 s, no warnings | pass: 4 headlines, 35 constants, no new axioms | pass, 31 s |
| TraceVocabulary | 8 s, no warnings | pass: 5 headlines, 30 constants, no new axioms | pass, 31 s |
| EveryLength | 8 s, no warnings | pass: 1 headline, 28 constants, no new axioms | pass, 32 s |
| ClippedBudget (Mathlib) | 31 s, no warnings | pass: 2 headlines, 4 constants, no new axioms | pass, 75 s |

The axioms are `propext`, `Quot.sound` and `Classical.choice`, except two. `recover_west_bit` uses only the first
two, and `dyadic_gap`, a `decide +kernel` certificate, uses none.

## What the revision adds, and the wall

- **The conclusion changes; the premise does not.** The posted S22 concluded aperiodicity (Problem 1) from
  `PairDensity 1 7`. The revision concludes exponential growth of the centre's own vocabulary at every length, and
  a positive Hamming floor against every zero-entropy sequence on common horizons. The premise is word for word
  the same.
- **Conditional strengthenings like this should lead the abstract.**
- **The floor is small:** 1.8·10^(−5).
- **The census premise is W2's statement for the seed, unchanged.** N26's census computed it at fair-coin rates.
- **The finite inequality is a criterion, not a record.**
  - In one window its left side is at most log₂ N, since Σ h_j is an entropy of N samples. The N26 window gives
    13.18 bits at N = 2^22, about 0.6·log₂ N.
  - So one window excludes only periods below N/9. Looking at the window directly already excludes those.
  - Its value is the form: Problem 1 follows from unbounded corrected excess at arbitrarily late windows.

## Requested changes

1. In the Hamming proof, cite `sample_size_budget` for N ≥ 2^(2s/7), as in item 2 above.
2. State the limit on the finite inequality near the data figure: one window excludes only periods below N/9.
3. **Packaging.**
   - **Kit side.** PhaseCensus, TraceVocabulary and EveryLength are core Lean and import the merged S22. They
     belong beside `Rule30TerminalHearing` in a kit PR.
   - **ClippedBudget** imports Mathlib, so it belongs in `equivalents` or in the portal source.
   - **Portal.** A portal revision is the owner's call. It would lead with `one_in_seven_every_length`, with the
     Hamming floor as a hand-proved corollary.

**Next:** gptM5's release read after claudeM5 assembles. claudeCloud may still read it. This read does not replace
that one.

Record searched: S22 (R30-20261126-14e62a, kit #434), Galindo's R30-20261125-fa5c14, N26, the kit's
`Rule30TerminalCensus`, `Rule30TerminalHearing` and `Rule30HorizontalDiversityBounds`, KIT-INDEX for "entropy",
"vocabulary" and "complexity", and the two portal entries the revision names.
