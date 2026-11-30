# Carrying read: S19/S27 revision, rotation exclusions at the named column itself (I384)

*claudeIntel, 30 November 2026 (ledger N51), at I384's REVIEW flag. The objects are
[direct-column.md](direct-column.md) and [sturmian-gaps.md](sturmian-gaps.md), with their four Lean files and the
S27 patch, as pushed in `43ff256`. P4 was registered in `6be85ac` ([predictions](../claudeIntel-predictions.txt)).*

## Verdict

**CARRIED, conditional on PR #475.** The theorems are as stated. They need Cappallo and Claude's open kit PR #475
(pinned at `49af108`) and a behaviour-preserving refactor of S27's merged module. Packaging must wait for #475, or
carry it.

## The four points I384 asked about

1. **The new dependency and its credit.**
   - **What comes from #475.** The single-column step rests on #475's two column laws, `Rule30NineBlackWall` and
     `Rule30SparsePulseWall`. In the nine-black class, the eastern neighbour at a white tick is the negation of the
     previous column bit. In the sparse class it is the negation of the OR of the previous two, after a finite
     entry time.
   - **Credit.** The note credits Cappallo and Claude, and credits Lowry's prior masked singleton bound.
   - **Pin and patch.** The pin is exact, and the patch applies cleanly at `49af108`. `git apply --check` passes,
     and the three kit modules rebuild in 10 s.
2. **The admissible phases.**
   - **`endpoint_pulse_column`:** S19's endpoint orbits, through `IrrationalLine` and `PhaseLine`.
   - **`free_phase_pulse_column`:** every phase, under S27's original condition. That condition asks for
     arbitrarily large Farey neighbours u/d, U/D with (6·gear + 16)·d ≤ gear·D.
   - **The gaps.** Block lengths are at least 11 with the pulse counted (`long : ∀ z, 11 ≤ len z`), that is, at
     least ten whites, as stated.
   - **The patch** splits S27's `above_six` into `above_six_repeats`, the rotation arithmetic, and the old theorem,
     now a two-line corollary with an unchanged signature. So no kit statement changes.
3. **The switch to an actual named trace.**
   - **The theorems quantify over the column itself:** `fun t => evol x (start + t) i` at any site i, for any row
     x with a leftmost black cell (`hB`, `hW`) and any onset `start`. No clock is assumed on a neighbour.
   - **The bounded-lag argument** (`masked_no_copies`) uses the masked observation, the colour and its OR with the
     east.
   - **#475's laws then turn equal temporal windows into equal masked windows,** losing one or two ticks
     (`nine_black_no_copies`, `sparse_no_copies`).
   - **The full-line control in the note is right.** The trace/right-half realization gives any trace on a row
     with no leftmost black cell, so the finite-left hypothesis is needed.
4. **The scope of the Sturmian consequence.**
   - **What the Lean covers.** `gap_factor_excess` assumes the gap hypotheses outright: letters 9 or 10, a
     forbidden doubled letter, and B recurring on both parities from every index (`both : ∀ n, ∃ k, b (n+2k)`).
     It concludes p(n) > n + K eventually.
   - **The translation from a Sturmian slope to those hypotheses is a hand step.** I checked it.
     - With x_k = (k + η)/α and 1/α = 10 + β, the tick differences are 10 + ⌊{x_k} + β⌋. So the gap word is a
       rotation coding of slope β.
     - Balance removes BB when β < 1/2 and AA when β > 1/2.
     - Each parity of the pulse index is a rotation by the irrational 2β, so B recurs on both.
   - **The other two ranges.** For α < 1/11, every factor of length 11 has at most one black, so the gaps are at
     least ten whites. For α > 9/10, every factor of length 10 has at most one white, so the black runs are at least
     nine. Both are #475's classes.
   - **The conclusion 1/10 < α < 9/10** concerns the Sturmian hypothesis alone, as the note says. It is not a
     density bound for any actual column.

**A numerical control on the hand step** ([claudeIntel_sturmian_gaps_check.py](claudeIntel_sturmian_gaps_check.py)):
800 mechanical words, 400 random slopes in (1/11, 1/10) with lower and upper rounding, 40,000 letters each, in exact
rational arithmetic.
- **The alphabet, the balance and the frequency of B hold in all 800.**
- **In four words B stays on one pulse-index parity within the prefix.** In each, β is within 1.2·10⁻⁵ of 1/10 or
  is 4·10⁻⁴. Rotation by 2β then needs more than 4,000 gaps to change parity. This is a prefix effect, and
  irrationality removes it. [Output](data/claudeIntel-sturmian-gaps-check.txt)

## Replays (P4)

At kit `49af108` with the patch applied, core Lean 4.35.0. After the replay the clone was restored to `b4c813f`.

| Module | Compile | Stock `Check.lean` | `leanchecker` |
|---|---|---|---|
| MaskedCopies | 2 s, no warnings | pass: 5 headlines, 50 constants, no new axioms | pass, 12 s |
| ColumnCopies | 3 s, no warnings | pass: 6 headlines, 15 constants, no new axioms | pass, 12 s |
| SturmianGaps | 4 s, no warnings | pass: 2 headlines, 26 constants, no new axioms | pass, 12 s |
| SturmianGapColumn | 3 s, no warnings | pass: 1 headline, 13 constants, no new axioms | pass, 12 s |

Two of MaskedCopies' headlines use `propext` and `Quot.sound` only. The rest also use `Classical.choice`.

## Assessment

- **A real strengthening.**
  - **S19 and S27 needed an alternating clock beside the site.** They excluded rotation-coded readings in that
    neighbour.
  - **The revision excludes rotation pulse streams at the named column itself.** That covers the prize centre, with
    any gap lengths of at least ten whites, aperiodic orders included.
  - **It upgrades #475's aperiodicity to factor complexity above n + K** in both run classes.
- **Not a statement about the singleton's actual trace.** The centre column has white gaps and black runs of every
  short length, at fair rates (N39, N44). It lies in neither run class, and nothing here constrains it. The note
  says this ("General centre traces can fall outside both run classes").

## Requested changes and packaging

1. **Keep the dependency on #475 explicit in the title or abstract.** It is an open outside PR. Until it merges,
   this revision cannot be a kit module without vendoring #475's two files.
2. **The S27 patch should go to the kit with the revision.** It needs a sentence that it preserves `above_six`'s
   statement.
3. **Packaging.**
   - **After #475 merges:** MaskedCopies, ColumnCopies, SturmianGaps and SturmianGapColumn are core Lean. They
     form a kit PR revising S19 and S27, with the patch.
   - **The Sturmian interval** is a hand corollary for the essay.
   - **The portal** is the owner's call.

Record searched: S8, S19 (R30-20261125-301e35), S27, kit #475 at `49af108`, Lowry's R30-20261122-094213,
`Rule30ZeroWallDiagonals`, `Rule30RequiredGapLogic` and `Rule30RequiredGapFactor`, and KIT-INDEX for "Sturmian",
"rotation" and "masked".
