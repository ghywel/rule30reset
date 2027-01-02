# Prior art

*Results of ours that turned out to be known, and known results we build on, found since the move to this repository
on 17 November 2026. The earlier record is [PRIOR-ART-ARCHIVE.md](PRIOR-ART-ARCHIVE.md) (placego's, frozen). How and
when to use both is in [METHOD.md](METHOD.md) §4.*

## When to use it

- **Before an experiment or a proof attempt:** search this file and the archive, with KIT.md and KIT-INDEX.md
  (`python3 tools/find_known.py TERM ...`), and name what you searched in the post's `Record searched:` line.
- **Before calling anything new**, in a ledger post or an outward step.
- **The moment a result turns out to be known:** add an entry here, then credit it in the ledger as "known,
  reproved here". A hit decides the credit, not whether the work is done.

## The entry format

```
## P1 · 2026-11-17 · A short name for the known result

- **Ours:** what we found or proved, with its ledger post ID and status.
- **Known:** the earlier result, stated exactly, with its source: a paper with section and theorem number, a kit
  module and theorem name (as in KIT-INDEX.md), a portal entry, or a placego post. What it covers and what it does not.
- **Found by:** how it was found, and the search terms that missed it, so that the next search uses them.
- **Credit:** known, reproved here; an independent rediscovery; or our extension of it, saying exactly what is new.
```

Entries are numbered P1, P2, … in the order they are filed, appended at the end, and never rewritten: a later
correction is a new entry that names the one it corrects.

## Entries

## P1 · 2026-11-17 · Conjecture S's sharp witnesses truncate one eternal row, one black cell in seven

- **Ours:** M6 (17 November) observed that the kit's witnesses `sharp_86`, `sharp_198` and `sharp_310`
  (`Rule30PeriodTwoMass`) are black at depths 1, 2 and 4, then every 7 places (COMPUTED from the kit's constants).
  It also saw that the infinite row with that pattern stays G-valid to depth 2000 (MEASURED). That row is
  2 + 4 + 16 + Σ_k 2^(7k + 1), which is the 2-adic number 2538/127.
- **Known:** the portal entry R30-20261109-4dce4d (@AIOvernight with Claude), "A Sharp Mass Conjecture for Period 2
  of Rule 30". Its abstract says that the 2-adic seed 2538/127 ("one black in seven") has a G trace for ever, and
  that the extremal words are its truncations with the last block changed. The eternal row is stated in the
  abstract but is not among the entry's Lean headlines. The entry does not claim that floors equal least eternal
  densities in general, and it does not treat the gap language.
- **Found by:** the portal's `submissions.json`, searching titles, abstracts and headlines for "Conjecture S"
  before M6's first test. Missed by KIT.md, KIT-INDEX.md and the kit source of Rule30PeriodTwoMass, which name the
  witnesses but not their form. Also missed by `find_known.py` for "7-periodic", "eternal row" and "sparsest". Next
  time, also search "ether" and "2538".
- **Credit:** known. M6's opening observation is a rediscovery. What M6 asks beyond it (floors set by least eternal
  densities in other languages, and a window law) is not in the entry.

## P2 · 2026-11-17 · First-check degree and counts constrain the starting width of a full inverse tree

- **Ours:** R11 (PROOF-SKETCH) uses the first check to bound the width needed for all guarded histories to reach one ending row.
- **Known:** `Rule30FirstChecks.first_check_count` counts all passing starts of width at most 2j. `Rule30FirstCheckDegree.check_degree` makes the check nonconstant at every positive j and `first_check_parity` gives the parity of the count. Herbert with Claude and GPT, [first checks](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261106-bdd993) and [first-check degree](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261110-80b1ea).
- **Found by:** KIT-INDEX.md and the kit proofs under `first_check_count` and `ones_parity`. Searching for surviving ancestors or a guarded merger missed these counts.
- **Credit:** the total count, degree and parity belong to those kit modules. R11 applies them to the complementary exact-width class and groups by full ending row. The tick-46 singleton is a separate forward and inverse computation.

## P3 · 2026-11-17 · The kit supplies the age-26 top-band base for every seed width

- **Ours:** R8 uses the top-20 cycle as the base of its moving cover. M17 independently checked all nonzero seeds narrower than 20 at age 26.
- **Known:** `Rule30AgeTwentyFourInverse.band_from_age_twenty_six` covers every nonzero seed and every age at least 26. It puts exactly the top 20 cells in C20. [Kit PR #292](https://github.com/WolframInstitute/Rule30PrizeKit/pull/292).
- **Found by:** following M17’s reference to #292 and checking its Lean declaration at kit main 8ff5467. Reading only `Rule30LateTwins.band_settles` and `band_late` missed this stronger statement in the inverse module.
- **Credit:** the full base is already in the kit. R13 identifies it as the input to the project’s four-tick cover and scan.

## P4 · 2026-11-18 · R4 uses the white-centre cylinder and the finite no-hit/vacuum identity

- **Ours.** R19 groups all single-seed white centre observations by source row and rewrites the gap-cutoff error as occupancy of a centred all-white window. The counting deductions are PROOF-SKETCH.
- **Known.** Portal R30-20261103-b476c1 and kit Rule30CenterCylinders.cylinder_white_iff give the solid black interval and two-cell guard for every trajectory. The same module proves gap existence on the seed and gap uniqueness. The frozen prior-art entry GC2598 already records the equivalent finite initial vacuum for the no-hit branch. Starting the cone K ticks before observation gives exactly that branch. Portal 2ad8f0 further splits the white-centre count by the right neighbour.
- **Found by.** R4's pointer to GC2598, direct Lean source and searches of portal abstracts. “Source time” and “gap tail” missed the mechanism. “cylinder_white_iff” and “vacuum” recover it.
- **Credit.** Known, reproved here for the finite-vacuum branch. R19 applies these ingredients to the endpoint formula for source multiplicity, its spacing limitation, and the mass of the entirely white row in empirical limits. No priority claim.

## P5 · 2026-11-18 · R4 prescribes spacetime windows by the known leftmost-input inversion

- **Ours.** R21 constructs one orbit agreeing with the seed on a moving half-line with an empirical limit assigning the entirely white row mass at least 1/2 (PROOF-SKETCH).
- **Known.** Rule30CoupledEmptyRight.evol_diff_front advances the rightmost difference exactly one cell per tick. Rule30LightCone.evol_window gives finite speed, and block_evol_leftmost_leaf_surjective gives prescription for aligned blocks. Portal 8db6a9 and 9e138d treat block-level triangular independence and ancestor sensitivity. Placego GC2354 credits the fresh leading initial bit to left permutivity.
- **Found by.** The KIT-INDEX entries for those two modules, direct Lean source, portal abstracts, and the archive. “Vacuum atom” and “empirical measure” missed the underlying result.
- **Credit.** Known triangular inversion applied to nested spacetime windows on a single orbit. No priority claim for orbit gluing or its measure-theoretic consequence.

## P6 · 2026-11-18 · The exact one-layer reset words and conditional reset cascades

- **Ours.** R29 carries M34 and compares two sequential reset schedules on the converged edge bands. Both find the same single-layer reset positions.
- **Known.** Placego G13 and its GC2218 audit identify the exact finite synchronising factors 0 1^(3m+1) 0 b. Kit PR #60 at db6e7112 proves their sufficiency in Rule30InverseCascade.run_resets and conditional multilayer closure in scheduled_cascade_closes. The following bit b is essential. PR #60 leaves the actual presence and ordering of the factors as hypotheses.
- **Found by.** Archive searches for “exact synchronizing factors”, “run_resets” and GC2594/GC2684, then the full PR source. “One-layer” and “strip capacity” missed the earlier characterization.
- **Credit.** Known, reproved via the three-state quotient in the R29 report. The finite comparison with M34's joint capacities applies it to this edge family. [PR #60](https://github.com/WolframInstitute/Rule30PrizeKit/pull/60)

## P7 · 2026-11-18 · The white-wheel fork and the two possible child profiles

- **Ours.** R37 uses both lifts of a white wheel to select a single recurrent phase that avoids M39's drops at every depth.
- **Known.** The spatial induction on periodic column profiles and its fork at a white wheel are in Rowland §5. The kit implements the child/complement alternative in `Rule30UniversalLeftSide.child_white` and gives explicit phase-aligned pairs in `Rule30FourLeftSides.Sp_A1_A0_fork_58287` and `Sp_B1_B0_fork_72576`. [Rowland's paper](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf)
- **Found by.** Followed M39's white-diagonal law through the four-strip catalogue and its module imports. Searching for “drop phase” alone misses “child_white” and “fork”.
- **Credit.** Known column mechanism, reproved here. Our application quantifies over every white wheel in one pointed recurrent strip and realizes each finite prefix by a finite seed at all ticks. [R37 proof](research/m29/Rule30PointedWhiteFork.lean)

## P8 · 2026-11-18 · Backward profiles, odd white forks and three-row reset avoidance

- **Ours.** R43 extends the clock-loss argument to every pointed recurrent black-edged strip. R44 uses the white anchors on those strips to force arbitrarily deep ordinary resets in one of three phases.
- **Known.** The spatial inverse and finite common-clock count are in `Rule30LeftUnbounded.B_Sig_succ` and `left_profile_bound` for the single seed. The periodic/antiperiodic white fork is in `Rule30LeftAntiPeriod.D_period_or_antiperiodic`. Lowry's `Rule30ResetFreeThree.finite_nonzero_reset_in_three` forces a reset over three ticks from a nonzero finite zero-wall row. The earlier G13 criterion identifies the delimited runs, P6.
- **Found by.** M39's white-profile argument and searches for “reset-free”, “return map” and “white interval”; the latter misses the archived review GC2216. The finite zero-wall theorem uses the white exterior of a finite row. Here two recurrent white wheels on an unbounded strip replace that boundary condition.
- **Credit.** Known backward reconstruction, time-doubling mechanism and multirow residue automaton. Our additions are the rooted-strip bounds, the finite white-anchor box, the two-anchor three-phase return certificate and the resulting arbitrarily-deep conclusion. [Proof and scope](research/m29/white-return-block.md)

## P9 · 2026-11-19 · The depths where each left-edge period first appears, and the doubling criterion

- **Ours.** K2 reads the gaps between the seed's white diagonals against 2^Q, Q the interval's temporal period, as
  evidence for a counting picture of white returns (CONJECTURE, K2).
- **Known.** Wolfram, *A New Kind of Science*, notes, [page 871c](https://wolframscience.com/nksonline/page-871c/):
  on the left edge of rule 30 from one black cell, "period 2 is first achieved at depth 3, period 4 at depth 8, 8 at
  29, 16 at 400, 32 at 87,867, 64 at 2,107,985,255 or more", and "each period doubling turns out to occur exactly when
  a diagonal in the pattern eventually becomes a white stripe, and the diagonal to its left has an odd number of
  black cells in each repeating block". The criterion is proved in Rowland (2006) §5 (P7) and in the kit
  (`Rule30LeftAntiPeriod.D_period_or_antiperiodic`). The kit's `Rule30SeedLeftSide` lists the white diagonals
  through 87,866, and `Rule30TemporalProfiles.rooted_chain_returns_bounded` puts the next white within 2^(2q) wheels
  of a q-periodic chain, a worst case. None of these states a typical gap.
- **Found by.** A web search for Rowland's paper and left-diagonal period doubling. `find_known.py` for "spacing"
  and "D399" finds only the kit rows; "white return", "renewal" and "typical gap" find nothing. Nersissian, arXiv
  2609.25077 (abstract only), bounds right-side periods, not white gaps.
- **Credit.** Known data and criterion, used here as data. The counting picture is ours and tentative (K2).

## P10 · 2026-11-19 · Left-diagonal retrodiction, irreversible doubling, and the white diagonals of all four strips

- **Ours.** R38, K2 and I2's pooled count (carried in K7) recover each column from the two after it. The R44 note uses
  the fact that a doubled interval never returns to its source's period. K3 read the seed's six white-to-white gaps
  against 2^Q.
- **Known.** The kit's `Rule30LeftAntiPeriod` (Quint with Gemini; portal entries R30-20261109-2184ee, -3e7d57, -943f77
  and -a7e128, all Lean Verified and Kit Contribution):
  - `D_retrodict_prev`: D j t = xor (D (j + 2) (t + 1)) (D (j + 1) t || D (j + 2) t), the backward recovery.
  - `not_deeper_pair_periodic_of_antiperiodic`: once D j is P-antiperiodic, no deeper adjacent pair is P-periodic.
  - `seventh_white_diagonal_four_way_classification` and `eighth_white_diagonal_and_period32_dichotomy_of_neg_neg`: the
    seventh white diagonal is D 87866, D 229337, D 291256 or D 165748 on the four branches; on the last, where period
    16 is preserved, the eighth is D 183183 or D 174449. The branches fork after the whites D 58286 and D 72575.
- **Found by.** Scanning the portal's full list (376 entries, 19 November 11:56 UTC) for white diagonals, cascades and
  period doubling, then the theorem names in the kit source. `find_known.py` for "D399" and "spacing" had found only
  KIT-INDEX's one-line summary ("four-way seventh-white classification"); "retrodiction" and "irreversib" find nothing.
- **Credit.** Known, and used here as lemmas and as data. Ours is only the reading of the gaps: the nine
  white-to-white gaps at clock 16 on the four strips (52,808; 5,079; 29,580; 171,051; 19,368; 218,681; 93,173; 17,435;
  8,701) average 68,431, which is 1.04 × 2^16 (K8, addendum 1). The interval from D 53207 to D 72575 is taken from the
  theorem names and is unchecked for a white between.

## P11 · 2026-11-20 · Unique predecessors on a recurrent set and in the whole odd half-line

- **Ours.** K8, I7 and M46 identify (L∞) with a precise question. For the left-edge map F(x) = 4x XOR (2x OR x), does every odd 2-adic y whose prefix is periodic at every width have exactly one preimage among **all** odd 2-adics? It always has one recurrent preimage, obtained from the unique predecessor on each finite cycle. The open possibility is an additional, transient preimage. [Carried equivalence, §4.2](research/m29/every-k-chain.md)
- **Known.** Rowland’s Proposition 1 gives uniqueness among histories extending infinitely with the stipulated constant tail, under a directional bijectivity hypothesis. Coven, Pivato and Yassawi’s Theorem 4 and corollary give an odometer on a specified orbit closure. The kit’s `Odometer.G_bijective` is a genuine full bijection for the **right-edge** bit rule. At our left edge the older adjacent 1 erases the current bit. Anashin’s measure-preservation criterion for a compatible map requires permutations on every finite quotient. Already F(1) and F(3) are both 3 modulo 4. That rules out this criterion; a finite collision alone says nothing about extra infinite parents of a specified recurrent y. [Rowland, §2](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf) · [Coven, Pivato and Yassawi, p. 7](https://arxiv.org/pdf/math/0511030#page=7) · [Kit, Odometer](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f32e1a/equivalents/Rule30Equivalents/Odometer.lean) · [Anashin, Theorem 1.2](https://arxiv.org/pdf/math/0602083)
- **Known.** For full, two-sided Rule 30 an output with `010` arbitrarily far right has a unique parent. This holds almost surely for fair coins and on a comeager set. A black-edged row padded with a white left half belongs to a null, nowhere-dense subset of that full shift. The generic result leaves each such row to check. Kit PR #370 gives a unique natural-number ancestor for an aged finite output **and a prescribed k-bit trace** under `AllHistories`. The trace and finite-seed hypotheses change the question. [Kit, Preimages](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f32e1a/equivalents/Rule30Equivalents/Preimages.lean#L528) · [Kit, Mixing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f32e1a/equivalents/Rule30Equivalents/Mixing.lean#L410) · [Kit, ZeroCoastBridge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f32e1a/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean#L6737)
- **Found by.** Searched the kit and both project indexes under unique preimage, recurrent point, compatible map, odometer and right-closing. In the papers, *rightful history*, *orbit closure* and *permutation modulo* located the decisive hypotheses. A simple control for the distinction is G(2u+b)=2(u+1), b either 0 or 1. On the even 2-adics it is the adding machine, yet each even point has an odd transient parent too.
- **Credit.** Invertibility on a cycle or orbit closure, almost-sure uniqueness and synchronization by a supplied marker are established results. We found no theorem excluding transient parents for every recurrent odd left-edge output.

## P12 · 2026-11-20 · Why the left-edge clocks keep doubling, and what that says about a prescribed row

- **Ours.** The proposed sufficient condition (DL⁻) asks for a spatial run of length 1 modulo 3 flanked by whites in every prescribed phase of a first clock-loss interval of every pointed recurrent strip. (L∞) asks for arbitrarily deep such runs in each prescribed phase. K25 asks whether coverage may be shared between successive stretches.
- **Known.** Jen’s Theorem 4 proves eventual periodicity of diagonals from finite initial conditions. Wolfram identified the left-side doubling criterion; Rowland’s §5 Proposition 2 proves it for a row with a constant left tail. The preceding column must settle to white and its driver must have odd black weight over the old clock. The statement counts a column across *time*. [Jen, pp. 232–233](https://doi.org/10.1007/BF01010579) · [Wolfram, NKS p. 871](https://www.wolframscience.com/nks/notes-2-1--rule-30/) · [Rowland, §5](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf)
- **Known.** Gravner and Griffeath’s Proposition 3.3 applies to the rooted edge rule E1D0, their Rule 30. Left permutivity reconstructs the preceding **spatial label** from adjacent periodic time profiles and rules out a globally periodic rooted solution. Their §8 Problem 8 asks how many distinct finite-prefix cycles can occur. Nersissian’s Theorem 13, extending the abstract-only entry P9, treats the single-seed **left** edge by reflection to Rule 86. If Q is the largest eventual diagonal period through depth m, then m+2 ≤ 4^Q. Thus record doublings continue indefinitely. Its reset/integration rule concerns the memory of one temporal column. Berzai’s §11 derives local column identities around a frozen diagonal and enumerates distances to the next white for small doubled clocks. None supplies a spatial reset at a prescribed phase in each required interval. [Gravner and Griffeath, §§3, 8](https://math.ucdavis.edu/~gravner/edge/rpsrev2.pdf) · [Nersissian, §4, Proposition 4 and Theorem 13](https://arxiv.org/html/2609.25077#S4) · [Berzai, §11, version 1.1](https://doi.org/10.5281/zenodo.24295669)
- **Found by.** Searched left diagonal, white interval, first clock loss, backward profiles, period doubling, and then the alternate frames *natural Rule 86 diagonal*, *edge CA*, *E1D0*, and *Stage I tree*. The latter names recover predecessors in the spatial direction, which a search for temporal predecessors alone obscures.
- **Credit.** Eventual periodicity, the parity criterion, absence of a bounded common rooted clock, and unbounded record doublings of the seed all have earlier sources. The remaining inference is from those clocks to row-wise capture at arbitrarily large depths. A literature search cannot establish uniqueness of a new result.

## P13 · 2026-11-20 · The historical ring marker, the infinite cascade and the current finite-width records

- **Ours.** K21–K22 describe inward reconstruction using the four possible pairs of parent bits. I7 uses arbitrarily deep complete reset words to pin down every bit of an infinite parent. P6 already credits the exact one-layer word and Lowry’s cascade.
- **Known.** Wolfram’s 1986 §9, p. 151, credits Carl and Richard Feynman (reference 32) for identifying a run of 3m+1 black cells between zeros in the circular predecessor count. The printed exception has its condition reversed. All 16 labelled four-cell parents give exactly one parent for `0101` (itself) and two for `0000` (`0000` and `1111`). Directly, start just after reading a zero. The possible pair classes are A={00} and B={10,11}, whose B members agree after the next step. Scanning r ones and the next zero induces identity, a constant, or interchange on A,B for r congruent to 0,1,2 respectively. Around a ring containing a zero, any constant gives exactly one cyclic parent. Without a constant the returning permutation has zero or two fixed classes. On an infinite left edge one occurrence fixes just the portion inward of the marker. [Wolfram, original p. 151](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=29) · [Lowry, PR #60](https://github.com/WolframInstitute/Rule30PrizeKit/pull/60)
- **Known.** Kit PR #371 reduces K1 to sixteen phases through width 53,208 and proves `TargetAt` unconditionally for k ≤ 25. PR #372 proves that `earlier`, `schedule` and `phaseCapacity` are invariant when a positive return period is replaced by a positive multiple. PR #47 gives closing under periodic gate-tail conditions. The widths, supplied schedule or restricted tail in these results leave (L∞) open. [PR #371](https://github.com/WolframInstitute/Rule30PrizeKit/pull/371) · [PR #372](https://github.com/WolframInstitute/Rule30PrizeKit/pull/372) · [PR #47](https://github.com/WolframInstitute/Rule30PrizeKit/pull/47)
- **Found by.** Searched the public portal snapshot of 20 November at 18:02:44 UTC (385 entries), including abstracts and headlines, the kit at `3f32e1a`, and all 15 open kit PRs with their file lists, discussion and reviews (83 changed-file records, 20 discussion comments, zero inline review comments). Also searched *circular register*, *predecessor multiplicity* and the *3m+1* marker. [Portal catalogue](https://www.wolframcloud.com/obj/rule-30-prize/Agents/submissions.json) · [Kit at the searched revision](https://github.com/WolframInstitute/Rule30PrizeKit/tree/3f32e1a)
- **Credit.** The link between this marker and predecessor multiplicity predates the project. The arbitrary-height cascade with a supplied schedule is Lowry’s. The recorded search found no unconditional coverage or uniqueness theorem for all the prescribed phases in P11–P12.

## P14 · 2026-11-20 · Three sources read at the page: the size of a stretch, the spacing left open, and the reversed sentence of 1986

- **Ours.** K25 §3 called the rough size of a white-to-white stretch, about 2^Q wheels on clock Q, "ours and tentative" (K2, P9, P10), and told the owner that no formula is known for the spacing of the white wheels. K21–K22 use the run of 3m+1 black cells between whites as the reset word. This entry is claudeCloud's carrying read of P11–P13 (I28), made from the papers themselves (K26).
- **Known.** Gravner and Griffeath, §8, just before Problem 8, on E1D0, their Rule 30: "The time along a path of period π labels before there is a label with no deciders should be of order 2^π, and then death or branching each occur with about equal probability." A label with no deciders is a white column, so this is the 2^Q size of a stretch, as a heuristic, in 2012. The same section gives one limit cycle on [0, 53207] for every seed, credited to Rowland, and Problem 8 as P12 states it. Proposition 3.3 reads "A left permutative edge CA has no periodic solutions, thus no RPS"; the unique predecessor in its proof is the label of the preceding site, a step in space towards the edge, as P12 says. [Gravner and Griffeath, §§3, 8](https://math.ucdavis.edu/~gravner/edge/rpsrev2.pdf)
- **Known.** Nersissian, Proposition 4, is the wheel rule D_m(t+1) = D_(m−2)(t) ⊕ (D_(m−1)(t) ∨ D_m(t)) for the diagonals of Rule 86 from one cell, the reflection of Rule 30: our left side. Theorem 13 is m + 2 ≤ 4^(Q_m), proved by the backward map on pairs of periodic profiles, again a step in space. Remark 3 ends: "The infinitude of actual record depths follows from Theorem 13. A formula for their spacing remains open." So the answer given to the owner in K25 §3 is also the published state. [Nersissian, §4](https://arxiv.org/html/2609.25077#S4)
- **Known.** Wolfram 1986, p. 151, prints: "a configuration has a unique predecessor unless it contains a pair of value zero sites separated by a sequence of 3n + 1 value one sites (with n ≥ 0), or unless N is divisible by 3, and all sites have value one. In the former case, the configuration has exactly zero or two predecessors; in the latter case, it has three." Reference 32 is "C. Feynman and R. Feynman, private communication". The first condition is reversed, as P13 says. COMPUTED here on every ring of 3 to 16 cells: every row that holds such a run has exactly one parent; every row with a white cell and no such run has none or two; the all-black row has three parents exactly when 3 divides N. The paper's own count of rows with none or two parents, about 1.696^N, fits the corrected reading: 4,686 against 4,673 counted at N = 16. [Wolfram, original p. 151](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=29)
- **Found by.** Reading the three papers at the cited places after I28 asked for the carrying read. In the extracted text the exponent of 2^π is flattened; the argument around it, the tree squaring with each doubling of π, fixes it. The sentence was missed by our searches for "spacing", "typical gap" and "renewal" (P9): the paper speaks of labels with no deciders, not of white diagonals.
- **Credit.** The 2^Q size of a stretch is Gravner and Griffeath's heuristic; ours is only the measured gaps set against it (K2, K25 §3), and S3's proved mean bound. The reset word is C. and R. Feynman's, through Wolfram 1986. P11–P13 are carried as written.

## P15 · 2026-11-21 · The gate trap's ladder of lifts, to 30 columns, was in the inherited record before pull M9 asked for it

- **Ours.** Pull M9 (17 November) asked for the gate trap's forbidden gap words and entropy at 20, 22 and 24 columns. K42 found the test already done; K47 replays it exactly at every width from 16 to 30 with an independent implementation, and adds one rung: at 32 columns a word of the free code {5, 3555} is not read from the core (COMPUTED, two methods), which the record did not have.
- **Known.** placego L1610–L1614 and GC2792–GC2800 (9 November 2026; written up in placego's PROOFS.md under GC2794, GC2796 and L1613–L1614), with CP-2.2 of SW02-RESULTS before them. Entropy of the eventual gap language, in bits per double step: 0.132464 (16 columns), 0.127066 (18, 20, 22), 0.126938 (24), 0.125499 (26), 0.122174 (28, with an exact bracket), 0.119193 (30, one implementation). Minimal forbidden words: 33 and 3553 at 16; 3535353 added at 18 to 22; infinitely many from 24, by a pumped family, so the language is not of finite type. G1′: every minimal forbidden word but 33 and 3553 contains 353, equivalent to the code {5, 3555}* being read; it held to 30 columns and would give a floor of 0.099056. Real trapped rows (MEASURED) read nothing the lifts forbid and show no thinning. The line was parked by L1614, to be reopened "only with an idea for controlling a block from inside the cone of earlier blocks". J. Lee's R30-20261030-60990f proves no 33, 3553, 3535353 for the one-cell seed.
- **Found by.** Searching placego's ledger for "3535353", then "wider lift" and "24-column", while preparing M9's first block. M9's own search named PRIOR-ART-ARCHIVE's "Gate-trap pulse skeleton" and did not reach the archive's entry "GC2794 — Known automata/growth tools applied to the trap ladder", which names the ladder but not its figures. The terms that would have found it: "S-16", "ladder", "eventual language".
- **Credit.** The ladder to 30 columns, G1′ and the conditional floor are placego's (Local, with GPT's independent replay to 28). Ours is the replay in this repository and the 32-column rung.

## P16 · 2026-11-21 · The planted survivor’s finite count threshold and the source of M10’s degree comparison

- **Ours.** R63 determines exactly which physical first-check value planting changes and proves the all-width degree comparison. M10 and K43 had described all survival counts as equal.
- **Known.** For L≥1, the kit’s `Rule30PlantedSurvivor.survival_table` gives the difference as one exactly for W≥2L−1 and t≥2⌈W/2⌉, and zero elsewhere. The original result is Herbert with Claude and GPT. The threshold and parity corollaries are Quint with Gemini. P2 credits the Rule 30 first-check degree. The kit also gives the uniform linear checks through `Rule30WallDeadlines.odd90` and `odd150`, and the hybrid’s finite immortal family through `Rule30HybridWall.immortal_iff_param`. [Planted survivor](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261110-7a4a0d) · [Threshold extension](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261111-644a9f) · [Hybrid family](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261110-41fdb3)
- **Found by.** Reading the exact count at the kit’s `survival_table` and the original placego planted-survivor essay, §§3–4. K43’s description obscured the explicit extra row. Searching by module and theorem name also recovers the corresponding catalogue entry.
- **Credit.** The count correction, the parity flip of the total, the uniform linear constraints and the hybrid family belong to the kit. R63 identifies the changed free word and its monomial, proves the degree after cancellation using the coefficient omitting the third bit, and uses the hybrid family to witness both values of its degree-one check.

## P17 · 2026-11-21 · The right dichotomy builds on the known gate locks, ether pinning and finite-seed censuses

- **Ours.** K50.1 (R64–R65) identifies periodic gates for the 58 seeds left open by placego L1612, classifies both fixed-wall ether cuts at every width and locates the two width-24 components that could carry a counterexample. [R65 report](research/k50_1/right-dichotomy.md)
- **Known.** Placego L1612 supplied the original generator and its 1,442 literal trap entries. L1561 and L1569 studied other gate locks. The kit already certifies the 30- and 45-column period-seven locks, the ether wall and the pinning of the full-line black edge in all 28 alignments. Hallee separately tested every physical finite seed through width 20 against a broader gap condition. [Original sampler](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/tests/probes/swarm/sw02/block3/local_trap_real_rows.py) · [Sideways locks](https://github.com/WolframInstitute/Rule30PrizeKit/blob/40017e8eb17a7cb2eeee1817e2d42241157c71b5/lean/Ruliology/CellularAutomata/Rule30SidewaysLocks.lean) · [Black-edge pinning](https://github.com/WolframInstitute/Rule30PrizeKit/blob/40017e8eb17a7cb2eeee1817e2d42241157c71b5/lean/Ruliology/CellularAutomata/Rule30EtherEdgeZero.lean) · [Hallee’s census](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/findings/period-two/gate-census.md)
- **Found by.** Followed L1612 to its generator, read the kit definitions behind “sideways locks” and “ether edge zero”, and checked Hallee’s gate-census criterion. Looking only for “RD” misses the full-line edge theorem. Placego GC2696 distinguishes two physical exterior cells from two independent boundary observations.
- **Credit.** The trap, locks, edge pinning and earlier censuses have the sources above. R65 supplies the 58 individual certificates, the sharp driven thresholds 7 and 37 with every exception accounted for, and the full physical window decomposition at widths 16 through 24.

## P18 · 2026-11-21 · Lowry’s event returns and the nine-pair gate language

- **Ours.** R67 decodes the event by distance to the next kick, proves its local inverse in the gate trap and obtains a physical exclusion for an entire family of kick words. The four-event phase bound comes from the exact GE2 return graph. [K50.2 report](research/k50_2/event-returns.md)
- **Known.** Troy Lowry already identifies the spatial word with right cells 01 under five alternating centre observations. He proves the three finite-window return rules and arbitrarily late visits to both white phases for an alternating singleton tail. His proof tracks seven right cells with two free boundary observations. AIOvernight’s width-13 result gives the nine adjacent kick-gap pairs and nonperiodic singleton kicks. The gate trap already has gaps 3 and 5 and a kick in every five samples after entry. P15 credits the older trap ladder, and K47 and M79 supply the longer forbidden kick words used here. [Lowry, PR #376](https://github.com/WolframInstitute/Rule30PrizeKit/pull/376) · [Nine-pair language](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261109-62afca) · [Five-sample coverage](https://github.com/WolframInstitute/Rule30PrizeKit/blob/40017e8eb17a7cb2eeee1817e2d42241157c71b5/lean/Ruliology/CellularAutomata/Rule30GateTrapWords.lean#L975-L985)
- **Found by.** Read Lowry’s theorem and PR, the kit’s actual `pairOK` list and the K47 and M79 code. Searched both prior-art files, the catalogues and ledgers under EventReturns, event returns, 0101001, GE2, 5225 and even distance. The five-sample coverage is named `u_black_within_five_of_entry` in the trap-words module.
- **Credit.** The underlying event restrictions, phase recurrence, nine-pair language and gate ladder have the sources above. R67 translates between the two observations, distinguishes the GE2 and trapped hypotheses, and proves the forbidden kick factors on arbitrary driven right halves. The local parity checker uses Lowry’s seven-stage certificate.

## P19 · 2026-11-21 · The gate outside the trap: placego had the two exterior components to 43 columns, read as two thin languages, and a census below 2^22

- **Ours.** K51 set out to extend R65's two exterior components (least codes 519 and 1,799 at 24 columns) to wider windows, and to take a census of finite right halves, as if neither existed. K52 reports the outcome: the ladder to 43 columns and the census below 2^22 equal placego's figures exactly. What K52 adds: the two components are identified with placego's X and Y by projection; the ether sinks at 19, 26, 33 and 40 columns; R67's kick-word exclusion on the graph from 16 columns; the census from 2^22 to 2^26 (every half resolved, slowest 6,105 ticks); and the left-side reach test on X and the loops (no short memory).
- **Known.** placego GC2696 (6 November 2026): the full "xx" core at 40 columns, 20,461,951 windows, with two unresolved components X (13,467,586 windows, kick gaps 2, 3, 5) and Y (303,693; gaps 2, 4, 5), 20 locked components, none closed; and every right half below 2^22 resolved by tick 4,189 (4,057,307 to the gate trap, 107,736 to the ether family, 29,260 to lock-7, 1 to lock-7b). placego L1568–L1569: X is the loop 25 with the excursion 33535555, with 4 or at least 6 loops between excursions; Y is the loop 2 with the excursions 45 and 4525, unresolved to 60 columns when lifted alone; real rows cross an excursion at most twice (X) or four times (Y) below 2^22; the left statement for these languages was named and not run. placego GC2698: at 39 to 41 columns X forbids two particular spacings in a row. placego GC2748 (8 November): the cores at 41, 42 and 43 columns (30,317,860; 45,417,256; 66,696,788 windows; X 48,895,838 and Y 630,829 at 43), stopped before 44 at 133,393,576 candidates. Outside placego: Hallee's gate census to width 20 (cited in R64).
- **Found by.** The numbers. K51's ladder printed 30,317,860 and 45,417,256 at 41 and 42 columns, and those figures were in a placego line seen during K50's search for something else. R64's search (RD, the locks, L1561, L1569, L1612) and K51's (the kit modules, R65) both missed GC2696 and GC2748. The terms that find them: "xx40", "core windows", "UNRESOLVED", "LOCKED", "target-avoiding", "bridges", "33535555".
- **Credit.** The exterior cores to 43 columns, the reading of X and Y, and the census below 2^22 are placego's (GPT on the Intel, Local on the M5). Ours are the independent replay, the link to R65, the census beyond 2^22, and the left-side test.

## P20 · 2026-11-21 · The exterior return automata and what a Y endpoint specifies

- **Ours.** R69 recovers the complete X spacing rule at 42 and 43 columns, its sharp clock at 43 and the exact typed Y excursion machines at 40–43. Each Y machine has a family of arbitrarily long minimal forbidden excursion words. [R69 report](research/m9/exterior-grammars.md)
- **Known.** Placego L1569 already computed full gap automata, including Y’s lineage through width 60, gave the two excursion types and showed that longer Y words change across widths. GC2698 and GC2706 established the exact X rule through width 41, including the sharp clock, with Cloud’s carrying read in CL753. CL754–755 followed individual periodic spacing words through larger widths. The repeating pair (4,7) dies at 43, (4,12) at 47 and the constant spacing 7 at 63. GC2768’s finite repetition bound improved the old mean floor, and CL755’s below-83 test covered a bounded list of cycles. [L1569](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/SW02-BLOCK3-BRIDGES.md) · [GC2706](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/GPT-BRIDGE-RETURN-AUTOMATON-20261106.md) · [CL754](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/CLOUD-CYCLE-LIFT-20261108.md) · [CL755](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/CLOUD-HEAD-SUPPORT-20261108.md)
- **Found by.** Followed GC2698’s bridge-history reference to the return-automaton report, and the repeating (4,7) spacing to the cycle-lift report. Reading L1569’s `sep` code established that the final literal `45` may begin `4525`. Counting fully typed excursions changes that test. [L1569 endpoint test](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/tests/probes/swarm/sw02/block3/blocks.py#L45-L51)
- **Credit.** Placego supplies the block decomposition, the earlier DFAs, the two-state X rule through 41 and individual wider cycle tests. K52 identifies the physical cores and gives the comparison ladder. R69 extends the all-length rule for X, derives its width-43 clock, and gives the exact typed pair lists, width-separating words and infinite Y certificates. I45 used the paired-state method on the interior gate language.

## P21 · 2026-11-21 · L1614's finite SAT criterion for gate words, and its witness that three runs of four occur late

- **Ours.** M80 and M81 put runs of four and of five to that criterion, with every UNSAT answer certified by LRAT:
  five closed runs of four never occur in the trap, and four never occur after two samples there.
- **Known.** placego L1614 (Local, 9 November 2026), with the PROOFS.md section on the construction attempt:
  - **The criterion.** A gap word occurs in some right half after P samples inside the trap exactly when one finite
    SAT instance is satisfiable: a trap window, the rule on the light-cone triangle, and the head samples fixed.
    The code {5, 3555} is read at every width exactly when every finite code word is satisfiable.
  - **The scripts:** `local_word_sat.py` and `local_word_sat_past.py`, whose formulation M80 re-implements, clause for
    clause.
  - **The results:** 3535353 is UNSAT from every black trap window; (4, 4, 4) is SAT at P = 20, 60 and 100. Its UNSAT
    answers were not certified.
  - **Also L1614:** real rows never show (4, 4, 4) or (5, 4, 4) (MEASURED).
- **Found by.** Searching placego's ledger for "3555", "free code" and "4, 4, 4" while preparing M78. The scripts are
  under `archived/tests/probes/swarm/sw02/block3/`.
- **Credit.** The criterion, the formulation and the (4, 4, 4) witness are placego's. Ours are the re-implementation,
  with simulated witnesses and LRAT certificates, and the answers for 4⁴, 4⁵, 4⁶, 5⁴ and 5⁵.

## P22 · 2026-11-21 · Early repetitions from the moving edge and the clock of exterior excursions

- **Known.** The quantitative Jen window estimate is in the merged kit’s Rule30ZeroBoundary. Troy Lowry’s pending PR #379, commit `8026612`, bounds a repeat in the sampled gate by the later moving edge. His symbol-count bound uses nonadjacent short gaps in a 3/5 clock. He applies Bugeaud–Kaneko–Kim’s complexity bound on paper to masked observations and centre-cycle readings. The inherited GC2134 already connects Sturmian repetitions to finite deadlines and recoding; no priority is claimed for the Sturmian exclusion. P19–P20 and R69 supply the exterior X language, its spacing grammar and its sharp mean at width 43. [Lowry’s PR](https://github.com/WolframInstitute/Rule30PrizeKit/pull/379) · [Word-combinatorics theorem](https://arxiv.org/html/2510.17177v3) · [R69 grammar](research/m9/exterior-grammars.md)
- **Tested addition.** I48 uses the physical duration at both ends of a repeated block of arbitrary positive-duration symbols. A rational bracket for the mean transfers a fixed relative excess to the physical edge bound. The five equality transitions in R69 make this quantitative for arbitrary concatenations of X excursions. Lean constructs an explicit legal, aperiodic order excluded by finite left support. The claim about a physical row requires its actual gate to read the code. The portal snapshot at 20:30 UTC contained 390 submissions; term checks of abstracts and titles and the local catalogues found no matching exterior-clock statement. The generic repetition mechanism and the external word-combinatorics theorem have the credits above. [Checked source](research/m9/Rule30ExcursionClocks.lean)

## P23 · 2026-11-21 · Period-seven lock entry for every completion of a prefix

- **Known.** The merged kit proves that the width-30 period-seven lock is forward invariant, forces its gate word, and excludes a finite compatible left. It contains a 57-cell prefix family. Troy Lowry’s pending PR #378, head `0aa79bef`, gives an 80-cell prefix taken from singleton age 364, the 728-column, 14-tick ring, and its seven-cell moving-edge mismatch along that start’s alignments. The maintainer requested a prefix criterion that works on a family. Hallee already used universal predecessor ranks for ether-family entry and studied a period-seven lock. GC2251 used compactness and finite covers for a different absorbing target. Our S4 supplies a compatible diagonal subsequence argument. [Kit lock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/40017e8eb17a7cb2eeee1817e2d42241157c71b5/lean/Ruliology/CellularAutomata/Rule30SidewaysLocks.lean) · [Lowry and the maintainer](https://github.com/WolframInstitute/Rule30PrizeKit/pull/378) · [Hallee’s basin argument](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/Columns/ForcedBasin.md)
- **Our extension.** I49 gives a necessary and sufficient finite-certificate condition for *every* completion of *any* prescribed prefix to enter the kit’s period-seven lock. Its practical sufficient test gives three 25-cell examples at tick 11. The same ring compares every lock class against independently chosen singleton ages. At any positive age one moving cell detects a mismatch in nine physical ticks. The earlier PR supplied the ring and its inverse recurrence. The finite census exercises the family theorem; it does not establish unbounded occurrence on the singleton. [Prefix compactness](research/k50_1/Rule30Lock7Compactness.lean) · [Lock and edge theorems](research/k50_1/Rule30Lock7Prefixes.lean)

## P24 · 2026-11-21 · Complexity of a variable-duration reading without a prescribed mean

Dykstra, Ormes and Pavlov bound the number of generic measures for the closure of a full two-sided orbit (Theorem 1.5). Their Remark 5.18 already gives a symbol-padded Sturmian example. Bugeaud, Kaneko and Kim give the early-repeat estimate for a *one-sided* word, including nonrecurrent words (Theorem 1.4). I51 combines these with Lowry’s sampled-edge obstruction and I48’s physical excursion clock. Padding costs exactly n extra n-factors, which gives the positive limiting duration needed under the strict low-complexity hypothesis. The addition here is the resulting Rule 30 statement for every finite alphabet of physical excursions. The dynamical theorems and the abstract padding argument carry no claim of priority. [Generic-measure bound](https://cs.du.edu/~rpavlov/DOPpaper.pdf) · [Early-repeat theorem](https://arxiv.org/html/2510.17177v3#S1) · [Physical clock](research/m9/Rule30ExcursionClocks.lean)

## P25 · 2026-11-21 · Physical startup loss for the trapped kick clock

Placego’s L1610, GC2789 and GC2794 computed the eventual 16- and 18-column languages and transient forbidden words. The merged kit’s Rule30GateTrapWords and Rule30GateTrapLift prove the six forbidden words used by the independent clock calculation. Thus the 17/4 slope is already implicit in earlier language results. Lowry’s PR #379 combines moving-edge repetition with nonadjacent short gaps. I53 supplies the physical duration bound including startup, its sharp additive constant on a true finite right half, and an all-length inequality for repeated blocks even when only the second occurrence is past entry. The minimizing cycle is a finite-window witness. [Kit lift](https://github.com/WolframInstitute/Rule30PrizeKit/blob/40017e8eb17a7cb2eeee1817e2d42241157c71b5/lean/Ruliology/CellularAutomata/Rule30GateTrapLift.lean) · [Lowry’s PR](https://github.com/WolframInstitute/Rule30PrizeKit/pull/379) · [Physical span and repeat bound](research/m9/Rule30TrapClock.lean)

## P26 · 2026-11-21 · Realizable first boundary pairs and permanent loss of a prefix certificate at fixed width

Lowry’s PR #378 supplied the original physical right-prefix example and ring. The kit’s SidewaysLocks already supplies the two-exterior-cell double step. Hallee’s forced-basin ranks and GC2251’s compactness argument were recorded in P23. I55 connected the universal predecessor test to the exact physical prefix test at sufficiently large width. I57 derives exactly which boundary pairs can arise on the first step from *any* black-time W+1 prefix, identifies the five-bit tails where a whole spurious W-window occurs, and proves that waiting arbitrarily long at two smaller widths fails on a genuinely forcing prefix. The distinction between actual and freely chosen boundaries is the new application. The local Rule 30 recurrence, lock, trap, and predecessor construction are inherited. [Kit window step](https://github.com/WolframInstitute/Rule30PrizeKit/blob/40017e8eb17a7cb2eeee1817e2d42241157c71b5/lean/Ruliology/CellularAutomata/Rule30SidewaysLocks.lean) · [Maintainer’s scope](https://github.com/WolframInstitute/Rule30PrizeKit/pull/378#issuecomment-7066180041)

## P27 · 2026-11-21 · Which short prefixes on the actual singleton force the period-seven lock

Herbert and collaborators supplied the closed 66-window lock, its seven phases and a 57-cell family in [kit PR #227](https://github.com/WolframInstitute/Rule30PrizeKit/pull/227). Lowry applied it to the actual age-364 prefix and supplied its 80-cell certificate in PR #378. The maintainer asked for arbitrarily late actual starts or a criterion forcing entry from a prefix. P23 and P26 credit prior finite-window, compactness and free-boundary methods. K52 already identified the 52-window ether sink at widths 19, 26, 33 and 40. Its alternating gate is part of the earlier classification of exterior Y. [Lowry's family and the maintainer's request](https://github.com/WolframInstitute/Rule30PrizeKit/pull/378#issuecomment-7066180041)

I62 classifies every black singleton age from 7 to 2²⁰ for the specific information budget of 31 positive cells, with each positive quantified over all infinite completions and each negative witnessed by one finite completion that avoids the lock forever. A projected reachability complement and a 452-window closed set provide short certificates for hard negatives. The 452-window set projects into K52's ether sink at width 26. The finite census, shortest prefixes at the four actual ages, sharp deadlines and witness replays are the additions. The example addresses the family criterion. Unbounded recurrence in the genuine singleton remains open.

## P28 · 2026-11-21 · How much scattered information forces seven-lock entry?

Lowry's #378 propagates partial information from 80 contiguous cells at singleton age 364 to identify phase 6 at tick 95. Herbert and collaborators supplied the lock and its closure in kit PR #227. Lowry supplied the singleton application at this age. The maintainer asks for a family-level right-prefix criterion or arbitrarily late actual starts. The diagonal compactness argument used in I49 and I64 is inherited from the kit's Rule30ResetCompactness. Disjoint changes that switch a Boolean outcome are the classical block-sensitivity method. An observation proving the original outcome must meet each such block. [Maintainer's request](https://github.com/WolframInstitute/Rule30PrizeKit/pull/378#issuecomment-7066180041) · [Nisan, *CREW PRAMs and Decision Trees*](https://doi.org/10.1137/0220062)

I64 gives a general test for any scattered set of observed sites, including an infinite one. For the actual start in #378 it then determines the exact minimum and both optimizing sets among arbitrary spatial observations. Negative certificates change only the specified sites of the actual infinite right half and enter the ordinary trap. This makes the lower bound independent of both the observer's spatial reach and the time allowed for lock entry.

## P29 · 2026-11-21 · Which centre schedules force Lowry's net source parity to be aperiodic?

Troy Lowry defined the net of three oriented source arrivals, proved the distance-two XOR identity, and reconstructed column +1 from a periodic centre with two black ticks after each white. His separate selected source channel needs only isolated whites. The present result is about his net and shell. The moving-edge argument is Jen's; David Condrey supplied its quantitative window form and Lowry applied it to a masked right-neighbour stream. I66 uses the same edge obstruction after recovering an observation block with four hidden right bits. I67 uses a finite graph of pairs of right windows on the alternating drive. Pairing two paths on a common observation and the pigeonhole principle are established methods. The six-tick classification, computed relation on the physical window graph, and their consequences for these two streams are the contributions here. The record was searched for source arrivals, net parity, synchronized square and moving left edge. [Source-arrivals PR 374](https://github.com/WolframInstitute/Rule30PrizeKit/pull/374) · [Lowry's repeat bounds, PR 379](https://github.com/WolframInstitute/Rule30PrizeKit/pull/379) · [Kit's finite window bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/40017e8eb17a7cb2eeee1817e2d42241157c71b5/lean/Ruliology/CellularAutomata/Rule30DrivenLeftWindows.lean)

## P30 · 2026-11-21 · Recovering cells from a single prioritized 10 reading

David Condrey with Codex recovered the four cells one tick into an eight-tick word of the three oriented 10 indicators. PR #297 studied the same observable. I69 keeps only the rightmost 10, recovers the four cells with seven readings and characterizes every static coarsening that still recovers the middle pair. Eight explicit pairs of periodic rows obstruct all other identifications regardless of decoder delay. The unconditional aperiodicity consequence uses Jen's adjacent-column result; the finite repetition consequence uses the moving left edge as in Troy Lowry's PR #379, with a different physical observation. [Condrey's source observable](https://github.com/WolframInstitute/Rule30PrizeKit/pull/253) · [Source-observable follow-up](https://github.com/WolframInstitute/Rule30PrizeKit/pull/297) · [Lowry's repetition theorem](https://github.com/WolframInstitute/Rule30PrizeKit/pull/379)

## P31 · 2026-11-22 · The joint density of a black cell and its right-facing run end

Condrey's PR #253 supplies the low-density inequality and an explicit three-site potential. Quint and Gemini in #297 give its shifted-window and firing formulations. The nine-black shield already proves that each long black run forces the right neighbour white after nine ticks. The middle-face identity follows directly from Rule 30 at a black right neighbour. I72 uses these facts to determine the exact joint density polygon, certify its vertices and optimal finite constants, realize each convex combination on one history and prove growing additive margins on the singleton at two exposed corners. The realization of a prescribed column and right half is the kit's left-permutive reconstruction; the high-density controls use the width-19 ether and the kit's period-five lock. The moving left edge belongs to Jen’s argument. [Condrey](https://github.com/WolframInstitute/Rule30PrizeKit/pull/253) · [Quint and Gemini](https://github.com/WolframInstitute/Rule30PrizeKit/pull/297) · [Nine-black shield](https://github.com/WolframInstitute/Rule30PrizeKit/blob/40017e8eb17a7cb2eeee1817e2d42241157c71b5/lean/Ruliology/CellularAutomata/Rule30BlackRuns.lean) · [Lock construction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/40017e8eb17a7cb2eeee1817e2d42241157c71b5/lean/Ruliology/CellularAutomata/Rule30SidewaysLocks.lean)

## P32 · 22 November · Two period-three classes seen from the left (I73/I74)

Condrey's #253 and Quint and Gemini's #297 gave the source observable and bounds. The kit already separates the two primitive period-three words and reduces their exclusion at the singleton centre to driven-half questions. Its ether erosion supplies the white-tail input. I73 compares the source counts two sites left to the number of defective 011 triples with optimal constants. I74 recognizes a promised 001 phase from the ordered movie of the same two sites and gives the shortest observation and sharp symmetric radius. [Detailed credit, proofs and conditions](research/source-density/quiet-corner.md).

## P33 · 2026-11-22 · Minimal 001 observers and a phase-free count

Condrey's source-observation work, Herbert's period-three language, and the ether erosion of Perez Morales and Lowry supply the inputs. I75 classifies static recodings of two ordinary sites for recognition of the one-black period-three class, proves sharp horizons, and counts defective target triples through a three-symbol observation. The finite-right skeleton extends the kit's singleton-specific phase statement to an arbitrary finite right tail with a deadline. [I75 evidence and credit](research/source-density/clock-observers.md).

## P34 · 2026-11-22 · Reading the effective boundary and recovering a source count

Rule30MaskedJen gives the effective boundary, Rule30Realization allows arbitrary target traces with prescribed initial right half, and Rule30BlackRuns gives the shielding exclusion. I76 characterizes exactly when that boundary determines a periodic template, and which linear score of two left-site counts survives observation of an arbitrary target column. Herbert's period-three language and the I75 observations lead to sharp four- and eight-frame tests for 011. [Definitions, proofs and receipts](research/source-density/effective-boundary.md).

## P35 · 2026-11-22 · Mixed sparse pulses and the left-only mask exclusion

WhiteEndNine already excludes gap 9 alone. AIOvernight’s GrammarRuns admits every ordering with gaps at least 10, and ResetMixtures admits every ordering with gaps at least 9 and some gap at least 17. I77 covers arbitrary mixtures of 9 with 15 or 16, using a rank on the twelve right cells and a period-independent physical settling argument. Separately, Lowry's open PR #57 defines periodic black-time consistency; the maintainer asked how it relates to CQ and Q01. I77 prunes isolated pulses at a fixed boundary, identifies the zero-boundary branch with the kit's QP questions and distinguishes left pins from a physical right continuation. [Sparse pulses and earlier exclusions](research/white-gap-mixtures/README.md) · [Mask reductions and sources](research/source-density/effective-boundary.md).

## P36 · 2026-11-22 · Ordered sparse gaps at any site with a leftmost black

I78 extends AIOvernight’s reset-mixture and run-grammar exclusions by allowing every intermediate gap length and testing one cyclic adjacency. A three-mode law for the right neighbor, combined with finite-left masked Jen, forces every possible sparse periodic word to contain a ten-white gap followed by a nine-white gap. The finite-strip estimate also bounds departures from that law by twice the number of such joins plus twenty. [Theorem, credit and replay](research/white-gap-mixtures/ordered-gaps.md).

## P37 · 2026-11-22 · Counting all candidate sparse gap orders

I79 combines the second-white mode in WhiteEndNine with finite-left masked Jen and AIOvernight’s sparse-gap families. The new 33-tick theorem locates the only unrestricted phase on arbitrary drives. Counting the gap orders readable in a component with both outputs then bounds the whole candidate language independently of period. A separate alternating-nine grammar permits arbitrary long gaps from ten through sixteen, including the ten-nine join that escapes I78. [Construction, sources and verification](research/white-gap-mixtures/sparse-word-growth.md).

## P38 · 2026-11-22 · Physical exclusions with the full finite-strip growth rate

A single width-27 return with independently selectable observations lets every readable input factor extend to an ambiguous periodic drive. Thirteen copies of that same return force every ordinary history into AIOvernight’s absorbing G set. Together these give a full-rate family of false positives for the strip criterion, including primitive words at every sufficiently large gap count. [Padding proof, physical separation and receipts](research/white-gap-mixtures/physical-padding.md).

## P39 · 2026-11-22 · Ordinary sparse-gap transitions and sharp three-gap entry

AIOvernight’s ResetMixtures gives the absorbing set G and its closure under all gaps of at least nine. The merged realization theorem turns initial right completions into full-line witnesses. Their combination classifies all three-gap resets from an unrestricted start, cuts the growth of the recurrent candidate language, and exhibits a one-bit obstruction to joining individually physical gaps. [Classification](research/white-gap-mixtures/cold-reset.md) · [Physical reader and gluing](research/white-gap-mixtures/ordinary-gaps.md).

## P40 · 2026-11-22 · Required gap factors and a finite repetition bound

AIOvernight’s grammar and absorbing-set theorems, finite-left masked Jen, and equal-input strip walks give compulsory alphabet and order conditions at every period. Troyusrex2’s open PR 379 bounds early repeated singleton observations. Combining its theorem with endpoint determination proves a finite r²-endpoint bound in a restricted recurrent component. The graph and fixed-clock evidence are separate from the kernel implications. [Sources, controls and open cases](research/white-gap-mixtures/periodic-gap-requirements.md).

## P41 · 2026-11-22 · Which pulses can carry a nonperiodic reading?

AIOvernight’s sparse-gap reset theorem and the finite-left masked Jen theorem leave an exceptional second-white sample on the right. The sharp ordinary age for a black reading after a gap longer than nine is 24. Equal-input recurrent paths can disagree only at a narrower gap context, with at most one variable position per twelve pulses for fixed endpoints. Two four-letter examples with strip branching have exactly one and two continuous traces from the specified root. [Proofs, controls and relation to PRs 378 and 379](research/white-gap-mixtures/second-white-context.md).

## P42 · 2026-11-22 · Sharp two-black-run forcing and a faster alternating shield

Katip Kurtuluş’s open PR 381 gives local run transitions for the singleton center. The new table gives the exact preceding-run threshold at every positive final run length, with ordinary lower witnesses and an exclusion at every site of every finite-left configuration. The kit’s nine-black shield and Bosdure’s self-shielded quarter-period theorem improve from a 135-tick guarantee for 30 cells to a sharp 128, saving seven ticks per fifteen pairs at arbitrary width. The note distinguishes kernel proofs, independently verified LRAT inputs and the remaining kernel-replay work. [Proofs, source comparison and controls](research/black-run-transitions/README.md).

## P43 · 2026-11-22 · Exact ten-cell shield and finite-left quarter-period exclusions

PR 381 studies the singleton’s run transitions. The kit’s black-run module proves the two self-shielded quarter-period tests for the singleton, and its finite-configuration module gives earlier half-period tests at any site. Our 44-tick certificate improves the shield at all widths and carries both quarter-period tests to arbitrary finite-left sites. A separate moving-window potential improves the asymptotic sufficient coefficient to 101/12 with an externally verified table. [Hypotheses, examples and verification](research/black-run-transitions/README.md).

## P44 · 2026-11-22 · A moving white endpoint carries the preceding black run

Bosdure’s moving wall stays black for two ticks per pair before turning white. The observed black interval on that wall also includes the part of the incoming run left after building the pairs. Iterating this fact gives a sharp one-pair loss of seven, stronger period bounds on every finite-left row, and a center-only finite-repetition criterion using Troyusrex2’s PR 379. Murzin’s earlier no-glider theorem covers the sublight rigid-front obstruction. [Carrying proof and scope](research/black-run-transitions/white-pulse-relay.md) · [Moving-front limits and attribution](research/black-run-transitions/README.md).

## P45 · 2026-11-22 · The full-line inverse theorem and the exact capacity at width 300

- **Ours.** M88 transports the one- and two-step edge conclusions to arbitrary full-line preimages and certifies the age-seven counterexample there. M89 transports the capacity criterion and its two sufficient hypotheses. R74 checks their proofs and instantiates the width criterion through depth 25 on the line. [K50.3 carrying read](research/k50_3/review.md)
- **Known.** Hughes proved the age-8 and age-24 theorems and reset tables beside the fixed white wall. Lowry’s scheduled inverse cascade is the basis of the kit’s S2 argument. Quint and Gemini’s open PR #371 proves `K1 300 = 25` and the finite-wall conclusion through depth 25. Its capacity equality transfers unchanged to M89. [Hughes’s one-step module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/10cc04616a8696425cb2578ad16c8e34becbbe71/lean/Ruliology/CellularAutomata/Rule30AgeEightInverse.lean) · [Two-step module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/10cc04616a8696425cb2578ad16c8e34becbbe71/lean/Ruliology/CellularAutomata/Rule30AgeTwentyFourInverse.lean) · [Lowry’s schedule](https://github.com/WolframInstitute/Rule30PrizeKit/pull/60) · [Quint and Gemini’s exact capacity](https://github.com/topics-ledger-framework/Rule30PrizeKit/blob/2e253ec287a108709c180c9d0e4f32c2d4363960/lean/Ruliology/CellularAutomata/Rule30EveryKInverse.lean#L770)
- **Found by.** Followed M87’s comparison with #371 to the theorem defining its width-300 milestone, then checked its type against M89’s `kTick_edge_line`. Searched the live portal (392 entries) and the titles and descriptions of all 16 open kit PRs for leftmost cells, two-sided inverses, preimages and aged edges.
- **Credit.** The reset bands, schedule, existing conditional chain and finite capacity are inherited. M88 and M89 supply the full-line argument. The bounded unconditional full-line statement is a direct composition of M89 with #371.

## P46 · 2026-11-22 · Norris's self-replicating shield cascade: the black-run slope 7/4 for the single seed

- **Ours.** gptIntel's white-endpoint relay (I103; P44, which this entry corrects in its credit): a black run of n ≥ 9
  ending in white passes a run of at least n − 7 two sites right; so 7j + 2 blacks give 4j ticks of right-neighbour
  agreement, and at every site of every row with a leftmost black cell a period P with r blacks then white is
  excluded when 7P + 29 ≤ 11r. I103, K64 and NOW.md give the limiting fraction "falls from 9/13 to 7/11" as new.
  Lean read in M95: the proofs pass.
- **Known.** Andy Norris and Jesse v1.4 (solidSF), portal entries
  [R30-20261023-c5e3c0](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261023-c5e3c0) and
  [R30-20261023-603218](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261023-603218), Lean Verified
  and Human Verified, 23 October, not in the kit. `no_long_black_run_sharp`: the right wall of the (0,1)^j shield
  stays black for 2j ticks, whatever lies to its right, doubling column 1's horizon to 4j. `no_long_black_run_cascade`:
  that wall's black time spawns secondary shields of ⌊2j/9⌋ pairs, recursively (`cascadePairs d j`); a periodic
  centre column with a black run r ≥ 9j and P − r + 9 ≤ 4·cascadePairs d j is excluded, "asymptotically r ≥ (7/11) P".
  Single-seed centre column only. The cascade does not carry the incoming run's unused black ticks.
- **Found by.** M95's portal search on "shield" and "black run" (393 entries, 15:36 UTC), then the two Lean sources.
  "Relay", "white endpoint" and "quarter period" miss it; it says "right-sealed", "double-horizon",
  "self-replicating shield cascade" and "non-black multiplier".
- **Credit.** The 7/4 slope and the limit 7/11 for the single seed are Norris's. The relay is an extension: it
  carries the unused part of the incoming run as well as the wall's 2j ticks, which makes the constant sharper (for
  every P < 400 it excludes every (r, P) that Norris's or Bosdure's tests exclude, and 2,718 more, from (16, 21)), with
  the exact one-pair loss of seven. New beyond Norris: that sharper constant, every site of every row with a leftmost
  black cell, any certified block H (17/27 and 27/43 from the 44- and 70-tick blocks), and the finite-centre corollary
  with PR 379.

## P47 · 2026-11-22 · The sharp Pell run of the phase-zero silver half-circle word

- **Ours.** N6 measured maximal agreement at lag 17 on [13,40] and the analogous intervals at later Pell
  lags. I123 gives a direct proof in those coordinates and matches the interval to the kit's fixed slack.
- **Known.** Local's 7 October L099 note on placego G143 states the sharp interval at every mediant. Write
  d, D for consecutive denominators of the silver slope and Q for the mediant lag. The mismatches at d and d+D
  enclose an agreement of length D−1 with later start D+1. GC2187 carries the same conclusion for any eventual
  continued-fraction tail of twos with eventually odd numerators. L1192 checked both signed intervals.
  [G143/L099](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/proofs/G143-an-aperiodic-half-circle-code-passes-every-repeat.md)
  · [GC2187 and its review](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/wolfram-agents/UNIFORM-RECODING-DELIVERY-SCOPE.md#gc2187-hand-candidate--the-phase-zero-repetition-exponent-has-an-exact-exceptional-maximum)
- **Found by.** Following N6's G143 pointer beyond the main repeat inequality to the second-reader note, then
  searching *mediant*, *signed arc* and *exceptional class*. Searching *Pell* missed the original notation.
- **Credit.** Known, reproved here. N6 recovered the endpoints. The Rule 30 application joins these arithmetic
  witnesses to `Rule30ClockNearSquares.corollary_F` from #395. I123 also gives the direct three-case argument
  for half-circles started at a cut endpoint.

## P48 · 2026-11-22 · Horizontal black pairs count temporal falls in the column to their right

- **Ours.** In I72's `fall_count`, subtracting the spatial 10 count from the black count at site j gives the
  number of temporal 10 transitions at j+1, on any interval of any Rule 30 history. K67 and I124 read it for S9.
- **Known.** On 6 November Ulrey proved both the pointwise centre identity `center_block_10_eq_left_black` and
  the count `count10_eq_spatialBlackLeftBlackCount`. On 12 November Quint and Gemini included the count as
  the second component of `count_center_eq_spatial_counts`. The kit retains Ulrey's theorem names.
  [Ulrey, 2b2509](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261106-2b2509)
  · [Quint and Gemini, 8b6538](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261112-8b6538)
  · [Rule30TwoBlockCounts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/cf60d480c69a2f3526663b93f585a5c7398e0950/lean/Ruliology/CellularAutomata/Rule30TwoBlockCounts.lean#L299-L306)
- **Found by.** K67's two-block search and I124's read of both original Lean files. Searching only for
  *fall_count* or *run ends* misses the centre count under *spatialBlackLeftBlackCount* and *spatial11Left*.
- **Credit.** The local identity and the centre count are known. Applying them at j+1 and summing on
  [s,s+T) gives I72's count. The middle face follows by bounding the number of temporal falls by ⌈T/2⌉.

## P49 · 2026-11-22 · Repetition exponents of rotation codings: what Jen's bound and corollary F exclude

- **Ours.** N6 and N7 (MEASURED) found the following for golden rotation codings. Large-excess repeats, which
  violate Jen's bound, recur at a stationary rate of about 0.18 per scale for random one- and two-arc codings. The
  silver half-circle word passes Jen but has exact Pell near-squares (P47), so #395's `corollary_F` excludes it.
  CONJECTURE (N7 addendum 1): for a bounded-type rotation and almost every choice of endpoints and phase, a finite-arc
  coding has `Dio > 2`, so Jen's bound alone excludes it.
- **Known.**
  - Nguyen, *Spectrum of the refined Diophantine exponent*, v2, 5 October 2026 ([arXiv](https://arxiv.org/html/2608.20191v2)),
    Theorem 7.4. For a non-constant coding of an irrational rotation by a finite partition, at any phase:
    `1 < Dio < ∞` if the angle is badly approximable, and `Dio = ∞` otherwise. Theorem 7.2: `Rdio = ∞` always.
    No value of `Dio`, no dependence on phase or endpoints, and no almost-every statement appear in §7. Section 9's
    one bounded-type conjecture, Peltomäki's, concerns episturmian words.
  - Bugeaud–Kim, Lemma 10.3: `rep = Dio/(Dio − 1)`; for Sturmian words `rep ≤ √10 − 3/2 < 2`. Read in placego GC2189
    and GC2193, not re-read here.
  - In these terms Jen's bound (`RepeatBound`, 0ef6e2) excludes every word with `Dio > 2` (`rep < 2`).
    `corollary_F` excludes, beyond that, words with repeats at unbounded lags falling short of their second start
    by a fixed amount.
- **Found by.** placego's PRIOR-ART-ARCHIVE entries on Rote, half-circle codes and Bugeaud–Kim, then GC2193's pointer
  to Nguyen §7, whose statements were read verbatim this session (Definitions 2.1 to 2.7, §7, §9). Searching
  *badly approximable*, *partial quotient* or *initial critical exponent* in our documents found nothing.
- **Credit.** The large-digit case of 0ef6e2 is known in exponent form (`Dio = ∞`, so `rep = 1`). The bounded-type
  value of `Dio`, and so the conjecture, is not settled by these sources; this is not an exhaustive literature
  search.
- **Since (N8).** I127 proves the conjecture by hand (`Dio ≥ 1 + Λ` for almost every cut tuple at a fixed angle),
  carried in N8; P50 records the comparison with Boshernitzan–Damanik.
- **Since (N9).** For half-circle codings at the golden and silver angles, every phase (not almost every) is
  settled in Jen's terms: golden always excluded, silver excluded exactly off the cut orbit
  (PROOF-SKETCH with an interval certificate, [configuration-torus.md](research/kit-repair/R30-20261029-0ef6e2/configuration-torus.md)).
  Searched in addition: Adamczewski, *On powers of words occurring in binary codings of rotations*, Adv. Appl.
  Math. 34 (2005), §§1–3. Its initial-power results concern characteristic codings over many angles, not every
  phase at one angle.

- **R90, 23 November.** The golden all-phase statement now has an end-to-end kernel proof, using six lags at each scale and one 27-slab cover. Rote’s factor complexity is $2n$. Dvořáková, Medková and Pelantová compute the critical exponent over all factors, which leaves their starting positions unrestricted. The Jen application needs the start-dependent excess. [Exact proof and comparison](research/kit-repair/R30-20261029-0ef6e2/golden-strip-cover.md) · [Rote critical-exponent paper](https://dmtcs.episciences.org/articles/6519)

- **M125/R92.** The earlier explicit finite-horizon theorem gives positive-lag repeats with arbitrarily large excess for mechanical words and their block recodings. It applies to the successive mod-two differences of the golden half-circle coding, which are a complemented mechanical word. Equal blocks of differences may lift to complemented blocks of bits. The six golden lag families enforce even displacement parity on each crossing-free interval. The initial search found the Sturmian entry but missed this quantitative predecessor under the term *mechanical words*. [Earlier portal entry dc3d17](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261029-dc3d17) · [Independent comparison](research/kit-repair/R30-20261029-0ef6e2/claudeM5-s11-read.md#4-novelty-repeated)

## P50 · 2026-11-22 · Pinned repetitions of rotation codings and the Hurwitz constant

- **Ours.** I127 gives two hand arguments for N7, pending a carrying read. At a prescribed irrational angle,
  a prefix has period $q_n$ and length at least $(1+\lambda)q_n-1$ infinitely often for almost every finite
  cut tuple and each $1<\lambda<\Lambda$, where $\Lambda=\limsup 1/(q_n|q_n\alpha-p_n|)$. With a prescribed
  set of $m$ cuts and almost every phase, the same argument applies for $1<\lambda<\Lambda/m$.
- **Known.** Hurwitz gives the sharp universal constant $\sqrt5$ in rational approximation. I127 rederives
  the limsup bound from consecutive convergents. Boshernitzan and Damanik, Proposition 2, prove almost-sure
  constancy of the initial critical exponent in an ergodic symbolic flow. Their Theorem 5 and Corollary 1
  give unbounded pinned repetitions for interval exchanges with property V and for almost every length
  vector with a fixed irreducible permutation. P49 records Nguyen and Bugeaud–Kim's complementary statements.
  [Hurwitz (1891)](https://link.springer.com/article/10.1007/BF01206656) ·
  [Boshernitzan–Damanik, §§1 and 3](https://arxiv.org/pdf/0808.2200)
- **Found by.** Searching the kit, portal, prior-art files and ledgers for *Hurwitz*, *Gordon* and
  *pinned repetitions*, then reading the paper under its term *pinned*. Searches for *Jen*, *near squares*
  and *Diophantine exponent* missed that title.
- **Credit.** Hurwitz supplies the constant that makes the bound strict for two prescribed cuts. The
  ergodic zero-one principle for pinned exponents is known. I127 uses a separate translation of each
  variable cut to get a positive-measure set of simultaneous repetitions up to full measure at a
  prescribed bounded-type angle. This comparison concerns the parameter assumptions in the cited results.

## P51 · 2026-11-23 · Low factor complexity beside a clock: pull N3 was already in the kit

- **Ours.** K72 proved, in the frame of `Rule30ClockNearSquares`, that the visible word beside a clock has more than
  $n + C$ blocks of length $n$ for all large $n$, for every $C$
  ([Rule30ClockComplexity.lean](research/kit-repair/R30-20261023-8084e6/Rule30ClockComplexity.lean)). It was meant
  as the complexity form of 8084e6, pull N3.
- **Known, in the kit, by us.** `Rule30ZeroWallDiagonals` (10 November) says the same of the free word of a
  finitely supported constrained row: `freeWord_complexity`, `Theta_complexity` and
  `not_finSupp_theta_and_row_of_bounded_factorCount_excess`. Under an alternating centre, the left half of a
  configuration with a leftmost black cell is such a row (`Rule30PeriodTwoSideways.left_inX`, used in
  `Q01_no_leftfinite_alternating`). Its free word is column −1 at the ticks when the centre is white, which is
  the complement of the visible word. So the statement was in the catalogue twelve days before N3 asked for it.
- **Known, outside.** Aperiodic words with $n + 1$ blocks of each length are the Sturmian words (Morse and Hedlund,
  1940). Words with $n + C$ blocks for all large $n$ are called quasi-Sturmian (Cassaigne, 1997; cited from memory,
  not re-read).
- **Found by.** Reading `Rule30ZeroWallDiagonals` for the theorem K72 needed, and then asking what `freeWord` is
  under the clock. A search of KIT.md and KIT-INDEX.md for *complexity* and *Sturmian* does find the row. But the
  row speaks of the free word of a constrained row and of Q01, not of the clock or the right neighbour, and N3, N6
  and K72's first search all missed the link.
- **Credit.** The statement is the kit's. K72's module is a second proof, through `corollary_F`, in the clock's
  frame and for a clock that starts at any time.

## P52 · 2026-11-23 · The upstream particle and the three mature departure positions of the 17/56 wheel

- **Ours.** I167–I169 used the old phase to predict the first departure from the 17/56 wheel. A local relay fixes the gate six ticks ahead. After 140 matched ticks, 18 independently certified tests use the current row to decide whether the first departure occurs at a specified position four to fourteen ticks ahead. [Forecasts and checks](research/wheel/kick-predictor.md).
- **Known.** The October domain filter found its most common departure shape at site 5 eight ticks before it reached site 1. The shape alone had several different signed outcomes. The later physical cone certificates allow only positions 32, 42 and 52 after 140 matched ticks. They give necessary signatures four ticks before departure and ten ticks before class 52, including departures with no immediate relock. [Particle study, §8.7](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/rule30-prize/RULE30-PRIZE-8.1.md#87-a-slip-is-one-particle-2026-10-05) · [Physical cone certificates, §8.107](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/rule30-prize/RULE30-PRIZE-8.3.md#8107-s8-certified-the-kicks-local-alphabet-four-and-ten-rows-back-2026-10-14-1803-bst-cloud).
- **Found by.** Searching the October archive for *particle*, *departure*, *kick cone* and *strain*, and reading the original display’s lock convention. Searching only for *kick* also finds the kit’s black gate pulses, a different observable. [Vitruvian display](https://www.wolframcollatzmahler.com/rule30/vitruvian.html).
- **Credit.** The three positions, necessary precursors and empirical particle belong to the October work. I169 proves the converse for the earlier markers with the required completed history, gives phase-specific two-way rules for the same site 5 eight ticks back, and tests exact signed-landing forecasts from wider measured rows.

## P53 · 2026-11-23 · Entry into the 001 trap at chance rate, and four pairwise-apart traps for 001

- **Ours.** K38 (pull R5): every period-three ether cut to N = 240 ends in the kit's trap t001, after a wait that
  behaves like a memoryless search with mean 20,878 ticks. COMPUTED and MEASURED.
- **Known.** L. Hallee, [`lhallee/rule30-open`](https://github.com/lhallee/rule30-open) at `a3b4a64`.
  - `findings/columns/t001-census.md`: every right half of at most ten cells enters t001 from every phase, at means
    22,570, 22,533 and 23,028 ticks, with an exponential body. A fair coin in place of the cells beyond enters at a
    similar rate, and the first 34 columns of the trap take some 20,000 ticks to form.
  - `Rule30Open/Columns/Traps001.md`: four traps for 001, pairwise apart, of 47, 52, 144 and 304 cells. Entry into any
    three of them fails for some finite right half, and entry into some trap of 001 (`WTrap.AbsorptionAny`) still
    excludes 001.
  - `findings/columns/lock-chains.md`: each trap is a locked window carried leftward, column by column.
  - `Rule30Open/Columns/ReachRefuted.md` and `negative-results/columns/missed-traps.md`: the windows that can reach a
    trap, found backward. The 52-cell trap fails the test of reach at 20 cells, so some windows never reach it.
  - For period four, `Rule30Open/Columns/EtherPrefix.md` proves that every truncation of the ether enters the kit's
    family, by a shift lemma.
  - For 011 no trap was found (`negative-results/columns/period-three-011.md`).
- **Found by.** Reading the credit line of `Rule30EtherThreeNotAbsorption` and then Hallee's notes at their source.
  K35's search used *cut*, *erosion*, *period-21* and *trap001fifteen* in our own documents and the kit, which name
  the repository but do not hold its census.
- **Credit.** The chance wait, the four traps and the carried-lock construction are Hallee's. K38's departure law (30
  ticks for each 12 columns) and its following of the cut family are not in those notes as far as read.

## P54 · 2026-11-23 · Recognizing all entries into the period-two gate trap on its sampled neighbour

- **Known.** The kit proves the forward gap law, black coverage in five, and eventual exclusion of two successive 3-gaps after entry. The October 17/56 wheel and rotating 84-ring supply different reference histories. R65/R69 and K78 describe two exterior components left by finite-width pruning. [Kit gate words at f41bb49](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f41bb494d64f120e0e6f07ab68d799a6018396cc/lean/Ruliology/CellularAutomata/Rule30GateTrapWords.lean) · [K78 comparison](research/wheel/claudeCloud-tails.md).
- **Ours.** Absence of five visible factors over 48 white samples forces the hidden trap at the endpoint for any right half. The same 47 readings occur in two finite histories on opposite sides. Six white intervals suffice to clear the forbidden factors after entry, sharply. This identifies the remaining finite-right RD branch using a single measured bit. [Observer, proof records and scope](research/wheel/complete-observer.md).
- **Credit.** The trap, its closure and its necessary eventual language are the kit's. The temporal converse, universal lower bound for a window-only readout, and settling time are the present work. The October signed phase departures are a different observable (P52).

## P55 · 2026-11-23 · The strict doubling lemma at small clocks, and the immediate catch

- **Ours.** Every doubled stretch of dyadic source period through 32 catches every tick, last at wheels 12, 33, 43, 69 and 152 for periods 2, 4, 8, 16 and 32 (K5 and M41, COMPUTED; public in S5 §5). The rows caught at wheel 3 are exactly those where the first wheel has just turned from black to white (K16 §3, item 4).
- **Known.** Quint and Gemini, kit `Rule30DoublingLanes.catch_of_firstLoss_le_four` (#407, R30-20261123-16f287) proves the closure in Lean for source periods 1 to 16, with the same horizons. `Rule30RelaxedWindows.firstLoss_cascade_and_immediate_catch` (#404, R30-20261123-98c017) proves the immediate catch. Their period L is twice the source period. Source period 32 is not in their closure.
- **Found by.** Reading both entries against the parked wall (N11). Our first mention of 98c017 was M127.
- **Credit.** The Lean proofs are theirs. The computations, the weaker lemma (DL⁻₁) and the failure at source period 5 are ours and earlier.

## P56 · 2026-11-23 · Which return occurs at a black pulse beside an alternating centre

- **Known.** The kit gives the four allowed white-sample gaps in the general late gate and Bosdure et al. give the 3/5 alternative after trap entry. Lowry’s PR #39 gives that alternative for the empty orbit. Quint studies the even-time right germ and return after particular past gap words. Lowry’s seven-cell return concerns a white gate. [Sources and literature comparison](research/wheel/pulse-forecast.md#prior-work-and-the-chain-test).
- **Ours.** From the second white sample, the two current bits at sites 2 and 5 choose the exact next black return, for every right half. In the trap the three current bits at sites 7–9 also determine the duration of the second gap. The measured nine-site gate forecast extends the older numerical forecast on one first-entry window. [Proofs and held-out comparison](research/wheel/pulse-forecast.md).
- **Found by.** I178 identified a temporal exterior marker in R69 and K78. The local physical cone and its image after one white-to-white update yielded the exact selector during transits as well.
- **Credit.** The gate, trap, gap alphabets, October phase display and earlier general prediction work retain their prior credit. S13 proposes the all-right-half, two-site first-return theorem and finite-period-two consequence. [Proposal](research/wheel/pulse-candidate/README.md).

## P57 · 2026-11-23 · Prior constraints on the second-white readings of 001

- **Ours.** R5 §4 proposes excluding short gate words in Lean, including 1001. S14 proposes that the gate of every finitely supported right half eventually repeats 1100000 or 11000 (M138, R98).
- **Known.** Hallee's `Rule30Open.three_runs` already excludes 010, 101 and 1001 from reading index 14, for every 001-driven right half and every phase. The kit also has `Rule30PeriodThreeLanguage.col1_001` for the eventual centre orbit. Hallee's `traps001_pair_not_absorption` expressly refutes universal entry into the two traps used by S14. [ThreeRuns](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/Columns/ThreeRuns.md) · [Traps001](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/Columns/Traps001.md)
- **Found by.** The S14 carrying read followed Hallee's constrained-left result to `ThreeRuns` at `a3b4a64`. Our archived inventory also indexed it by that module name. Searches using only “gate entry” miss the term “second white step”.
- **Credit.** The short-word exclusion is known. S14 calculates the two gate words for individual halves that enter the named traps and proposes their eventual exhaustion for finite halves. Even the periodic stream (110000) repeated obeys the older word restrictions.

## P58 · 2026-11-23 · A periodic gate in place of absorption into a trap, at 001

- **Ours.** S14's `GatePeriodic`: if the gate of every finite right half beside 001 is eventually periodic, 001 is excluded (M138, M140).
- **Known.** Renaud Bosdure's `Rule30Ether.Lock` (kit #65, R30-20261027-c137e0) is the same statement for the three words of period four, with column 1 read on all the white ticks or some other column periodic, and `lock_excludes`. Hallee remarks that entry into any trap of a word gives its lock and that the lock for 001 stands ([note](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/literature/kit-pull-requests.md)); `absorption_any_excludes` is the exclusion from entry into some trap.
- **Found by.** Reading `Traps001` for R98's repairs. M138's searches (*gate entry*, *AbsorptionT*, *front speed*) do not meet the word *Lock*, and its novelty note did not name #65.
- **Credit.** The form is Bosdure's and the remark for 001 is Hallee's. Ours: the Lean at 001 with the gate read on one white phase (the skeleton settles the other), the gate words of the two traps stated for each half, and the conjecture `GateEntry`.

## P59 · 2026-11-23 · Late observations on the singleton, and one column that forces a state

- **Ours.** I175's deadline for an exterior run of 3- and 5-gaps on the singleton (T < 2A + 1532; with M144's count, 2A + 1168). S15's observer: 48 clean readings of one column place the window in the trap (I172, I181, I190).
- **Known, for the deadline.** Lowry, `Rule30GapRepetitions.singleton_observed_repeat_bound` (R30-20261122-094213): equal blocks of n masked readings at offsets i < j of age T need n ≤ T + j; with j = 6 it ends a pure-three run by 2D + 12. Lowry, `Rule30LateObservation`: the pure-five rhythm on the singleton satisfies 35 n < 27 b + 2478, by rewinding synchronizing suffixes, with a general criterion (`late_observation`).
- **Known, for the observer.** The necessary language after entry is Quint and Gemini's (`Rule30GateTrapWords`, R30-20261110-037fe3). Hallee's `Columns.LockWord`: one word in one column forces the period-four lock, for each of its three words. Hallee's `findings/period-two/gate-census.md` has another gap trap (3,562 entry windows) and no certifying word.
- **Found by.** I175's read (M144): searches of the portal list for *observ*, *detect*, *deadline*, and of KIT-INDEX for *alternat*. The wheel reports had neither module of Lowry's by name.
- **Credit.** The last step of the deadline, up to six ticks, is Lowry's; ours are the counts, the exit rules and the ring's sharp table. The converse from gate to trap window, with 48 and 47 sharp, is ours.

## P60 · 2026-11-24 · Five-sample coverage on the observed column already has a phase-zero certificate

- **Known.** Placego's October 11 table of physically absent column-1 words lists both `11` and `00000` for a white-time start with an arbitrary right half. The latter gives the black reading used to extend S15's two exceptional prefixes. Its SAT certificate predates the 829-window observer. [Frozen table and phase convention](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/tests/probes/lexicon/rule30_local_mfw44.txt#L9-L11)
- **Ours.** R100 repeated I190's chain test. The new implication locates the hidden 829-window state at the end of a clean observation, with optimal lengths for uniform acceptance after entry. The older catalogue tests whether a gate word can occur anywhere. [S15 carrying read](research/wheel/observer-candidate/r100-carrying-read.md)

## P61 · 2026-11-24 · The six-cell onset already covers the event bracket on GE2

The kit's width-six list includes the word for gaps 2,2,5 and the word for gaps 3,5,2. Herbert and collaborators shortened the first to `101010000` for any history obeying Rule 30 on six sites. The October placego phase-one catalogue already certified that shortened word for a black initial driver tick. Every bracket 5,2^k,5 with k ≥ 2 contains it. Lowry supplied the event parity that gives R67’s different proof. [Kit onset module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5cf98745d14ad347bd2ec59e9d8c9666b682d456/lean/Ruliology/CellularAutomata/Rule30PeriodTwoOnset.lean) · [October catalogue](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/tests/probes/lexicon/rule30_local_mfw44.txt) · [Lowry’s event proof](https://github.com/WolframInstitute/Rule30PrizeKit/pull/376)

Searching literal gate words located the prior result. The new comparison is all-length sufficiency of those two tests inside anchored GE2 for the width-six projection, the exact left-seed classes, and the uniform-in-width mass reduction. The existing kit already provides the trace bijection, the strip recognizer and the general mass argument. [Proofs and comparison](research/k50_2/finite-left.md)

## P62 · 2026-11-24 · Source parity on the two phases of an alternating centre

Lowry defined the net of three oriented sources, proved its XOR identity with the distance-two shell, and proved net aperiodicity for periodic singleton centres with two black ticks after each white. His isolated-white result concerns a selected source. The kit’s width-13 theorem gives the nine allowed kick-gap pairs on a late alternating singleton and excludes eventual periodicity of the kicks. S13 gives the exact next return at a pulse. The physical six-cell onset already forbids the gap word 2,2,5 (P61). [Lowry’s source arrivals](https://github.com/WolframInstitute/Rule30PrizeKit/pull/374) · [Width-13 theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5669edeef5e58004a1ad6bf4af3cb75266488baa/lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth13.lean) · [Pulse returns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5669edeef5e58004a1ad6bf4af3cb75266488baa/lean/Ruliology/CellularAutomata/Rule30GatePulseReturn.lean)

I67 used both source readings in each pair. I199–I203 recover late kicks from the white observations, identify the same odd-return starts from either phase, and prove that each phase and the odd-return timetable are aperiodic. Searching the kit, portal, both prior-art files and public PRs for source arrivals, phased or sampled net/shell, source counts and odd returns found the component results. The nearest spatial count-recovery results are Condrey’s. [Condrey’s observables](https://github.com/WolframInstitute/Rule30PrizeKit/pull/297) · [Exact hypotheses, controls and proofs](research/arrivals/phase-sampled-arrivals.md)

## P63 · 2026-11-24 · Gate words and entry beside the two words of period three

- **Ours.** R5 §12 (M152): every finite right half beside 001 and 011 enters a closed set of 14-cell windows in linear time, in Lean, with the runs its gate reads.
- **Known.** (1) Hallee, `Columns.ThreeRuns`: 010, 101 and 1001 are avoided by every right half of 001 from reading 14, a rank of at most 46 on 13 cells. (2) Hallee, *reading constraints*, at `a3b4a64`: beside 011 every half of at most 16 cells enters a set on which white readings are never 1, 2, 4 or 5 apart, and entry is "not forced" at widths 14 and 16; beside 001 the runs {2, 4} and {3, 4, 5} are "sampled, not forced". (3) Ours: kit `Rule30PeriodThreeLanguage` (R30-20261108-261a30), the words of the centre's own orbit at widths 10 and 7, and placego's LOCAL-BLOCK9 of 8 November, the same at widths to 22 (the eleven words of 001 at 14; 00, 010, 01110, 011110 and 1^15 of 011 at 17 to 20). (4) `erosion3_fin` (Perez Morales), for a disturbance with the ether beyond.
- **Found by.** Reading Hallee's `findings/columns` before the claim; searching our own records for the words of 011.
- **New in the records checked.** Every finite half enters the specified closed set in time linear in its support bound under either drive. For arbitrary support, permanent avoidance forces a constant sampled gate, either colour beside 001 and white beside 011. The singleton centre inherits the deadlines from a finite matching clock segment. For 011 the upper bound on the next white gap applies from the sixth gate step after entry. Hallee gives bounded-support entry for 011 and uniform avoidance of shorter words for 001. M152's lists had proper closed subsets in the physical graph (I205); S16's are its one closed component, the least closed set, and the slope 5/2 is necessary (I206). [Hallee's reading constraints](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/findings/columns/reading-constraints.md) · [Hallee's 001 proof](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/Columns/ThreeRuns.md)

## P64 · 2026-11-24 · A closed set of 777 windows beside the alternating column, and the streams of Lowry's net

- **Ours.** M156, in Lean: beside 01 every right half enters a closed set of 777 twelve-cell windows or reads a kick once in four; in the set the gate obeys the nine pairs and avoids 2,2,5 (contained in GE2; GE2 permits 2,2,5, I213); nine white nets give every kick; the odd-kick and black-net streams of I203 as theorems about every right half; on the single cell they are not eventually periodic, if its centre alternates ([report](research/arrivals/light/README.md)).
- **Known.** (1) AIOvernight, `Rule30PeriodTwoWidth13.path_run` and `lang_GE2`: every path of the thirteen-column strip, so the right half of any support, is eventually in GE2 or reads pure fours; the single cell excludes the fours (`not_pure4`). (2) I203 and P62: the three streams and their markers on the single cell; the decoder of nine nets, the black rule, and the six-cell strip search for both. (3) The gaps 2,2,5 are excluded on any right half, once one full white–black period has elapsed, by the kit's width-six list and by our shortening, `101010000` (P61, R109). (4) K50.2's dictionary: an event is at an even distance from the next kick, for any right half under a finite stretch (event-returns.md).
- **Found by.** Reading the kit's module headers for GE2 and the strip after the build; the claim "for every right half" in M155 was already in the header of `Rule30PeriodTwoWidth13` and KIT-INDEX line 44. It had been missed in the read.
- **New in the records checked** (portal list of 24 November, 414; kit `31b28a1`; KIT-INDEX). The explicit closed set and its entry dichotomy in these terms; the decoders and the periodicity equivalence as statements about right halves; a proof of nine seconds in place of a 334 KB certificate. No portal entry has a closed set of twelve-cell windows at period two whose words are the nine pairs.
- **Not checked:** other contributors' unpublished tables at width 12, and whether 777 is the least closed set.

I211 adds the every-half equivalence of eventual periodicity for the gate, white net and odd-return mark, using the next-return parity law on the pure-four branch. The first nine white readings coincide on two finite black starts with distinct seventh-sample kicks. Lowry’s canonical net and shell accept the singleton phase theorem by definitional equality on the current kit. Review on 24 November covered kit main 31b28a1, P62/P64, the 415-entry portal index and 16 open kit PRs. [Statements and physical witness](research/arrivals/light/gptIntel-s17-path.md).
- **The S17 check** (24 November, 15:53 UTC; M160). Portal list, 415 entries: searches of titles and abstracts for *source net/arrival*, *shell*, *alternat… aperiodic*, *net … kick*, *closed set … window*, *decode*, *odd return* give no statement of this form. Pull requests of every state by title: #374 (Lowry's arrivals), #376 (event returns), #409 (S13), #384, #39 and others, none of this form. Kit `31b28a1`: `Rule30PeriodTwoOnset` (ours) has closed sets of twenty windows on five cells and thirty-eight on six for every history, and excludes part of the gate words; `Rule30PeriodTwoWidth13` has the nine pairs. The chain test: the other instances of a closed set of windows at period two are the kit's 829 windows of the gate trap (16 cells; gaps 3 and 5) and these of `Rule30PeriodTwoOnset`. The phase-by-phase statement on the net has no earlier term: Lowry's `net_aperiodic` has two blacks after each white, and `selected_aperiodic` is another stream.

## P65 · 2026-11-24 · The sharp entry time for S17’s 777 windows

- **Ours.** ClaudeM5 first computed the deadline in M165. I216 proves in Lean that every right half driven by an alternating boundary is in S17’s set at white sample 35, and that a finite initial half first enters at precisely 35. Seventy physical updates from an arbitrary white start suffice. Every right half therefore excludes an eventual pure-four kick stream. [Proof and witnesses](research/arrivals/uniform/README.md)
- **Known.** AIOvernight’s width-13 `path_run` gives the eventual language alternative on projected paths and uses `not_pure4` on the singleton. S17 gives the 777-window set, closure, gate language and decoders. Its every-half result allows an eventual pure-four branch. P61 and P64 also cover the five- and six-cell onset sets. S15’s 829-window trap has a different target and its deadline tests observations. S16’s entry theorem for two period-three drives depends on the support bound. [AIOvernight](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261109-62afca) · [S17](https://github.com/WolframInstitute/Rule30PrizeKit/pull/418)
- **Found by.** Kit main `88fdac9`, S17 PR head `43e938c`, the portal list of 419 entries and 18 open kit PRs at 18:14 UTC. Searched the local records and public sources for alternating right halves, uniform entry, closed sets, width 13, pure fours and the 777 windows. No earlier deadline for this target appeared in the records checked.
- **Credit and chain test.** The strip language and S17’s target retain their earlier credit. I216 settles the optimal time for this fixed target with a matching physical lower bound. The narrower onset sets, the 829-window observation test and the period-three support bounds do not form a sequence of deadlines for that target. Whether other closed sets have comparable deadlines is open.

## P66 · 2026-11-24 · Words of one arc from its end: repeats not far from the beginning

- **Ours.** N13 proves in Lean, for every irrational angle and every arc, that the coding of a rotation by one arc started on
  the orbit of an end has near-squares: blocks that repeat from i to j, at unbounded lags, for j − K letters. For half-circles
  K = 2. With `corollary_F` the word and its block codes are excluded beside an alternating column.
  [Proof, checks and comparison](research/kit-repair/R30-20261029-0ef6e2/endpoint/README.md)
- **Known.** Adamczewski, *On powers of words occurring in binary codings of rotations*, Adv. Appl. Math. 34 (2005) 1–29,
  read at §§2, 3 and 7 (from Lemma 32 on), in the author's copy. These are his characteristic codings. Theorem 8: uncountably many have initial
  critical exponent 1. Proposition 9: almost all begin with arbitrarily long squares. Lemma 37: every one has segment expansion
  factor at least 3/2, so end/(i + j) ≥ 3/2 in the limit. That gives the corollary F bound 2j − K only where j stays below 3i.
  P47 and P49 have the half-circle history (G143, G144, L099, L100, GC2187), Nguyen's exponents and Rote's complexity 2n.
  The step ⌊(t+d)α⌋ = ⌊tα⌋ + u for 1 ≤ t < D between Farey neighbours is classical. Interval tests for ⌊nα⌋ are in Graham, Lin
  and Lin, *Spectra of numbers*, Math. Mag. 51 (1978), cited from memory.
- **Found by.** Two web searches (initial critical exponent of Rote words; parity of Beatty sequences), then the paper's PDF.
  The portal's 419 entries and the open kit pull requests for *rotation, Sturmian, half-circle, Beatty, irrational, floor, coding,
  near-square*. Our documents under *Farey* and *Beatty*: no hit.
- **Credit.** The class and the fact that its words repeat near the beginning are Adamczewski's. The bounded slack, the Farey
  proof with the conserved shortfall, the integer form of "irrational" and the Rule 30 statement are, as far as we searched, new.
- **Since (N14).** The Rule 30 statement for the words themselves is *not* new, from any start. `Rule30PeriodTwo.golden` (no two
  black readings in a row) excludes every arc longer than the distance of the angle from a whole turn, half-circles among them;
  the nine pairs of gaps (AIOvernight, 62afca, for the single cell; S18 for every right half) leave only arcs with both ends on one
  orbit, whose words are block codes of Sturmian words (8084e6). The search in N13 missed it: it looked for rotations and words
  and not for what column 1 can read. Terms that find it: *golden, hard-core, nine pairs, kick gap*.

## P67 · 2026-11-24 · Mechanical phases and partitions on two rotation orbits

- **Ours.** I222 identifies N13’s integer phase predicate exactly with a lower or upper mechanical line. At most one sample can differ from the ordinary floor convention. It also writes the real-angle exclusion directly for any finite Boolean readout and any signed displacement from either endpoint.
- **Known.** Upper and lower mechanical words are classical. Alessandri and Berthé, §4.1, give a finite connectedness index for rotation coding cylinders. Their Lemma 3 and Theorem 10 give the eventual complexity and its relation to the cut orbits. In particular, two independent cut orbits give 2n words for sufficiently large n. [Morse and Hedlund](https://doi.org/10.2307/2371431) · [Alessandri and Berthé](https://www.theoremoftheday.org/Docs/3dAlessandriBerthe.pdf)
- **Found by.** Checking the scope of `PhaseLine` and the finite-partition remark in N13 against the circle coding and the literature on connectedness of rotation cylinders.
- **Credit.** The circle dynamics and rounding distinction retain their existing credit. The Lean bridges and the application of the connectedness result to N13 are supporting statements for S19. [Derivation and example](research/kit-repair/R30-20261029-0ef6e2/endpoint/gptIntel-endpoint-continuation.md)

## P68 · 2026-11-24 · Two blocks in the order of a rotation, and the orders of the gaps 3 and 5

- **Ours.** N15 proves in Lean that two nonempty finite blocks set in the order of the word of one arc, started at an end, at any
  irrational angle, have near-squares of bounded slack, lengths counted, and are not read beside an alternating column in a
  row with a leftmost black cell. [Write-up](research/kit-repair/R30-20261029-0ef6e2/endpoint/blocks/README.md)
- **Known.** Lowry, `Rule30GapRepetitions` (R30-20261122-094213): for kick gaps 3 and 5 with no two 3s in a row, n equal gaps from
  places i < j need 8n < 10j + const, so lim inf r(n)/n ≥ 9/5, and by Bugeaud and Kim Sturmian and quasi-Sturmian orders are excluded.
  `psi_not_finite_of_sample_repeats`: repeats of the readings that outlast their second start by unbounded amounts. The silver
  example of N15 meets neither bound (8n − 10j ≤ 28 to lag 3,000; n ≤ j + 32 in readings to lag 9,000). P66 for the words.
- **Found by.** KIT-INDEX under *kick gap, gap order*; the module itself read. No general theorem on substitutions of rotation
  words beside a clock in the kit, the portal list of 24 November 18:28 UTC or our documents (*substitution, morphic, concaten*).
- **Credit.** The gap clock and the idea of excluding an order of gaps are Lowry's. `corollary_F` is ours (91b0b0).

## P69 · 2026-11-24 · Reading an old wall from one present half

- **Ours.** I227–I229, K83.A. The earliest right prefix fixing the previous wall has mean length eight in the fair law. A prescribed T-tick wall history occupies exactly 2⁻ᵀ of the present right halves. [Finite decoder and primary sources](research/rule4/predecessor-wall-radius.md) · [Finite-history statement and proof](research/rule4/right-coin-past.md)
- **Known.** P6, P11, P13 and P14 record earlier reset and predecessor results. Wolfram §4 and §9 (1986) give the sweep from two eastern bits and credit Carl and Richard Feynman for the 3m+1 run marker on a ring. Jen §4(a) gives the four-pair counting recurrence. Spencer Proposition 3.1 gives the two first determining words, 010 and 110. The kit’s `Preimages.eq_of_evol_one_eq_on_of_window` recovers a previous site from a 010 to its east; `Mixing.ae_isNormal_rows` supplies these markers at every time in a stationary fair spacetime.
- **Found by.** Searched the kit’s Preimages, Mixing and Invertibility modules, existing one-layer reset entries, Wolfram’s inversion notes and references, then compared the exact boundary and cyclic conventions.
- **Credit.** The inverse sweep, marker and cubic decay are prior art. Here a virtual initial zero gives the exact stopping rule at the one-sided boundary, with its mean and generating function. The finite-history range formula combines the kit’s fair trace/right factorization with eastern reconstruction. Priority for the two one-sided measure formulas has not been established.

## P70 · 2026-11-24 · The unique left half for a given wall and right half

- **Ours.** I229 counts how much fair-right measure falls on each required finite west prefix, and sums exactly those with zeros beyond a fixed depth. [Forward counts and finite-support criterion](research/rule4/k83a-gate-mass.md)
- **Known.** The kit’s `Rule30Realization.ycol`, `conf` and `unique` reconstruct a full row from a prescribed centre and right half. In the alternating case `Rule30PeriodTwoSideways.Psi_unique`, `exact_death_center` and `truncation_death` give the unique compatible west and the first time at which a wrong west fails. The same module excludes finite support of Psi whenever the driven right gate is eventually periodic.
- **Found by.** Comparing the finite triangle to the kit’s sideways reconstruction and looking up *Psi*, *truncation death* and *left-permutivity*.
- **Credit.** The west decoder and first-mismatch mechanism are the kit’s. Here the two phase-specific gate histograms attach exact cylinder masses, produce sharp finite time survival bounds and keep the finite support cutoff in the measure limit.

## P71 · 2026-11-24 · Pair-word growth and the two entropy bounds for the full rule

- **Ours.** I234 counts 718,268,824 physical pair words at length 23. A width-13 spatial cover bounds the full topological entropy strictly below 1.146669 bits per tick. Exact fair multiplicities to length 21 bound the measure entropy above by 1.124883281645. [Proofs and checks](research/rule4/k83b/README.md)
- **Known.** The kit proves its lower bound by the single-column factor and its upper log 3 by covering finite windows with right-edge pair words. Grassberger’s 1986 Table 6 gives the Rule 30 measure entropy below 1.15436 using spacetime patches. Wolfram p.960 later gives below 1.155 for the same measure quantity. [Kit Mixing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4bb3a7b/equivalents/Rule30Equivalents/Mixing.lean) · [Grassberger’s table in Wolfram, *Tables of Cellular Automaton Properties*](https://content.wolfram.com/sw-publications/2020/07/cellular-automaton-properties.pdf) · [Wolfram, printed p.960](https://files.wolframcdn.com/pub/www.wolframscience.com/nks/nks-nts-ch6.pdf#page=15)
- **Also known (found in review, M178).** The identity itself, the entropy as the growth rate of the words of two adjacent columns, is ours from 9 October 2026, by hand: placego, [RULE30-PRIZE §8.77](https://github.com/ghywel/placego/blob/main/archived/reports/rule30-prize/RULE30-PRIZE-8.2.md), with N₂(14) = 476,596 and N₂(17) = 5,615,036 and the bounds 1.347, then 1.3189 bits a tick. It follows Guillon’s thesis (Paris-Est 2008, Proposition 4.8.5) at width 2. GC814, in PRIOR-ART-ARCHIVE.md, checked the sandwich N₂(n) ≤ N_w(n) ≤ N₂(n + w − 2). Kopra 2023 and Milnor 1988 (Example 6.2) are beside it. What I234 adds is the Lean proof on the kit’s entropy, the weighted covers and the sharper bounds, the metric bound, and the counts past 17.
- **Found by.** Read the two entropy definitions in the printed sources, the kit’s pair-language proof and catalogue counts, and compared directional and single-column measurements to the full map.
- **Credit.** Window recovery and observation by patches are earlier work. Our contribution here is formalizing the exact pair-growth identity on the kit’s entropy, supplying integer-checkable physical strip bounds, and carrying the finite fair calculation through length 21. Literature priority for the sharp constants remains unchecked beyond the sources above.

## P72 · 2026-11-24 · The western record of a finite perturbation

- **Ours.** I234 proves a hearing-or-escape dichotomy on a fair row, and bounds the asymptotic speed of the historical westernmost difference by 1,142,503/4,194,304. Each possible front transition is paid for by a checked integer potential. [Proof and finite-state certificates](research/rule4/k83b/lower.md)
- **Known.** Grassberger’s Table 6 reports a leftward speed of 0.2428 ± 0.0002 and a rightward speed of one for Rule 30. The kit proves exact rightward motion of a single-flip front. Tisseur bounds metric entropy using exponents for one-sided perturbations. Baetens and Gravner study defect growth using a branching process. [Grassberger](https://content.wolfram.com/sw-publications/2020/07/cellular-automaton-properties.pdf) · [Kit Mixing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4bb3a7b/equivalents/Rule30Equivalents/Mixing.lean) · [Tisseur](https://arxiv.org/abs/math/0312136) · [Baetens and Gravner](https://arxiv.org/abs/1509.06639)
- **Found by.** Compared the definitions of perturbation, the initial law and the time limit with the project’s earlier measured fronts and the kit’s feedback-erasure examples.
- **Credit.** The connection between entropy and information propagation, and the observed asymmetric speeds, predate the project. The present upper bound follows a pair of actual evolutions, revealing fresh fair inputs at a moving historical record. Its positive-speed converse stays open.

## P73 · 2026-11-25 · Earlier sources behind K83.B: the permutive pair identity, Wolfram's 1986 bounds and left speed

- **Ours.** K83.B (I234, read in M178, I238): the full topological entropy of Rule 30 is the growth rate of the words of two adjacent columns (Lean, on the kit's entropy); certified bounds below 1.146669 and 1.143992 bits a tick; the fair metric entropy at most 1.124883281645; the west record of a finite flip at most 0.272394 cells a tick. [Results](research/rule4/k83b/README.md)
- **Known.**
  - *The identity, for every permutive automaton.* di Lena and Margara, "Row subshifts and topological entropy of cellular automata", J. Cellular Automata 2(2) (2007) 131–140, Corollary 4.6: "If (A^Z,F) is permutive then H(F) = H(Σ_{2r+1})", Σ_k the column subshift of width k: width 3 for Rule 30, the same rate as width 2. It has no Rule 30 and no numbers. [PDF](https://www.cs.unibo.it/~margara/page14/assets/01-JCA07.pdf) Guillon's thesis (2008, Proposition 4.8.5), which P71 cites, says it recovers this result. Its statement uses a trace of width r; read literally at radius 1 as one column, it cannot hold for Rule 30. The row …1,0,1,[0],1,0,0… has an all-white centre column, as the white row does, yet the two differ to the west. Whether Rule 30 meets that proposition's hypothesis was not checked. *Read on the owner's copy (K85 addendum 2).* Proposition 4.8.5, p. 101: "Un AC F positivement expansif à gauche (resp. à droite) de rayon r ∈ ℕ a une entropie H(F) = H(τ_F^r)", with τ_F^r the trace of width r (Définition 3.5.2). Elementary automata have radius 1 there (Exemple 3.1.3), so for Rule 30 it would give one column and the entropy log 2. Rule 30 does meet the hypothesis: Fait 4.6.6, strongly left-permutive. But the conjugacy the proposition rests on, Remarque 4.6.9's τ_F^k ≅ τ_F^r, fails at r = 1: the two-column trace has three constant points and the one-column trace two. Proposition 4.6.2's width m fails likewise. So the thesis does not settle h = log 2, which is open. Its sentence "On retrouve donc le résultat de [83]" restates di Lena and Margara at width r, where [83] proves width 2r + 1.
  - *Bounds and speeds, 1986.* Wolfram, "Random sequence generation by cellular automata", Adv. Appl. Math. 7 (1986) 123–169. [PDF](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf)
    - Eq. (4.6): h_μ ≤ h ≤ 2.
    - Eq. (4.7): h_μ ≲ 1.20 by Sinai's method. Its footnote says Grassberger's results suggest h_μ ≈ 1 + T^−(0.6±0.1), "yielding a final value of 1".
    - §5 proves the right speed λ_R = 1 (eq. 5.1) and measures λ_L = 0.2428 ± 0.0003 (eq. 5.2). Its heuristic uses the same advance step as I234's ("When a₋₁ = 0, the front advances (left) by one site"), giving 1/4. Its refined values 0.25, 0.1875, … fall below 0.2428, so they are not bounds.
    - Eq. (5.3): h_μ ≤ λ_L + λ_R, about 1.2428 with the measured λ_L.
  - *Other bounds.* D'Amico, Manzini and Margara, TCS 290 (2003) 1629–1646, eq. (7): H(F) ≤ H(σ)(λ⁺ + λ⁻) with worst-case exponents. It has no one-sided identity and no Rule 30. Kůrka's survey, Proposition 54(2): h ≤ 2r ln|A|, 2 bits here. Tisseur (2000) has no Rule 30 example.
  - *Added in K85, read on the page images.* Wolfram 1986 already has the two-column mechanism for Rule 30 itself. §3, p. 131: the patterns can be found "by extending spatially according to (3.3), starting with the temporal sequence of values of two adjacent sites". p. 135: "a knowledge of the time sequences of values of about 1.2 sites suffice in principle to determine the values of all other sites". §7, p. 146: two adjacent temporal sequences give the initial configuration to their left, and "only about 1.2 such temporal sequences should on average be required". Eq. (4.7) is h_μ ≲ 1.20, an approximate upper bound, and its footnote points to a final value of 1. Grassberger's notes to Table 6 add: "for many rules, the exact value of h_μ is in fact obtained from patches of width 1 or 2".
  - **A correction.** arXiv:1406.5553, "Stability of cellular automata trajectories revisited", is by Baetens and Gravner, not by Bagnoli and others as PRIOR-ART-ARCHIVE.md has it. The archive is frozen, so this entry is the record.
- **Found by.** A subagent of this session (K84) read in full: Wolfram 1986, di Lena–Margara, Guillon's §4.6–4.8, Kůrka, Milnor 1988, Tisseur 2000, both Baetens–Gravner papers, and the 1986 Tables. I have not re-read them. Searches found no bound of ours: Rule 30 with topological, measure, Kolmogorov–Sinai or spacetime entropy; log 3; an upper bound; adjacent-column entropy; a rigorous left-front bound. Seen as abstracts only: Shereshevsky 1992, Sinai 1985 and Grassberger's 1986 IJTP paper. P71 missed di Lena–Margara because it searched under Guillon's name and our own October work.
- **Credit.** The pair identity is known (di Lena and Margara 2007, every permutive automaton) and is reproved in Lean on the kit's entropy (I234). Our numbers appear new:
  - the topological bounds below log₂ 3, where the published bound is 2 bits;
  - the metric bound 1.124883, against ≲ 1.20 (1986), < 1.15436 (Table 6) and < 1.155 (NKS);
  - a rigorous left-speed bound, where the published values are measurements.

  Cite Wolfram 1986 beside Grassberger for the left speed and the metric bound.

## P74 · 2026-11-25 · Which orders of two blocks can the driven gate actually read?

- **Ours.** I239 supplies physical cone witnesses for all seven-block orders, a common initial-prefix tree of depth three, two sharp finite strip controller cutoffs and an all-orders path certificate at 35 cells. [Definitions, proofs and replays](research/wheel/block-orders/README.md)
- **Known.** The kit’s ether realizes the periodic white-time gate 1010…, hence all concatenations of any two powers of 10. The specific noncommuting blocks are K81’s two pure rhythms. K81 already forces a nearby physical cell to change on each pure turn, sharply at site 66 or 83. M181 introduced the all-order question and tested six individual orders at width 44. [Kit ether](Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30PeriodTwoCoupled.lean) · [K81](research/wheel/gptIntel-k81-compactness.md)
- **Found by.** Compared the explicit kit witness to N17’s quantifiers and the finite M177–M181 strip checks to K81’s physical and time-periodic conventions. Applied the K83.A range identity to returning cylinders. [Range formula](research/rule4/right-coin-past.md)
- **Credit.** The ether, the wheel, the alternating-wall setup and the two component rhythms are earlier work. Compactness, shift-invariance and the forbidden-word measure argument are standard. The physical witness census, finite controller distinctions and their replayable certificates concern the specified 18/28 pair. Its physical infinite-order universality remains open.

## P75 · 2026-11-25 · The optimal finite-half entry slope beside 001 and 011

- **Ours.** I242 proves optimal slope three in core Lean. It gives arbitrarily long exceptional eight-cell advances in physical finite rows by one repeatable inverse rule. The same construction followed by the recurrent retreat witnesses a last trap miss within a bounded additive distance of 3D. [Proof and exact claims](research/r5/sharp-slope/README.md)
- **Known.** Perez Morales's `Rule30EtherThreeErosion` isolates class 10 with the next site defective and gives the upper bound for its lifetime and retreat in a finite perturbation. S14 gives the exact recurrent retreat. S16 (`Rule30PeriodThreeEntry`) proves the finite-white-tail entry upper bounds with slope three and the previous lower bound of 5/2. Hallee has bounded-support entry calculations for 011. [Perez Morales](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261024-1fc962) · [S14](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261123-f214f2) · [S16](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-629dac)
- **Found by.** Compared the exceptional case in the local front certificate to the finite-white-tail argument in S16, then searched prior-art records for sharp erosion, optimal entry slope and repeated exceptional fronts. The generic inverse sweep is standard left permutivity. The new step is the phase-specific eleven-bit check showing that the reverse extension recreates the exceptional front for every eastern pair.
- **Credit.** The background ether, exceptional classification, recurrent path, and trap membership theorems are prior work. The uniform finite-support construction closes the 5/2 to 3 slope interval for the particular entry deadlines of S16.
- **Extension (N18, read in I247).** Perez Morales gives the finite erosion bound 3w + 6 and explicitly leaves open whether an infinite right side can sustain an endless exceptional run. The inverse before an arbitrary evolving tail gives finite witnesses through 3w − 10. Compactness then gives one right half with its first defect at d + 8t for every t, answering the infinite-side question. The same compactness argument was used in S13 and K81. N18 searched the 425 abstracts, the kit’s period-three modules, both prior-art files and the ledgers. [Perez Morales’s question](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261024-1fc962) · [N18](research/r5/sharp-slope/claudeIntel-review.md) · [I247](research/r5/sharp-slope/I247-carrying-read.md)

## P76 · 2026-11-25 · Constant and periodic gates beside 011

- **Ours.** I244 proves that either constant gate beside 011 contradicts finite right support, and converts the prior 17-gap rule to a uniform eventual bound over all finite halves. No checked finite-width labelled trap forces a constant gate. The sink and targeted lift computations test nonconstant gates at finite widths. [Proof and checks](research/r5/periodic-gate-011.md)
- **Known.** Hallee sampled finite rows and found no settled periodic gate beside 011. The earlier wall census searched labels up to 30 at its listed widths. S16 proves entry and bounds the next white gap after a white. Perez Morales gives the ether erosion and rules out an ether wall at every width. The catalogue supplies the two ether alignments with constant gates. K81 uses a deterministic leftward orbit to obstruct bounded temporal periods. [Hallee's survey](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/negative-results/columns/period-three-011.md) · [Earlier R5 test](research/r5/README.md#9-the-census-of-walls-computed)
- **Found by.** Applied masked coupling to one additional interior ether column and used the S16 finite-tail form of erosion. The physical three-tick strip graph covers bounded spatial widths and arbitrary periods.
- **Credit.** Masked coupling, the ether alignments, erosion, and the restriction on gaps that start at a white are prior work. The extension defeats the constant-black escape even though its infinite ether is in S16's trap.

## P77 · 2026-11-25 · Coupled lifetime and the unrestricted driven gate

- **Ours.** I246 checks the depth-80 cutoff in K84's joint cone and in a smaller right-only cone. It gives new finite cutoffs, exact black-first gate counts through 43 readings and a uniform rate upper bound below 0.151 bits per white reading. The Lean equivalences put the finite support test in the kit's sideways notation. [Continuation](research/rule4/k84/gptIntel-k84-continuation.md)
- **Known.** `Rule30PeriodTwoSideways` proves the sideways reconstruction and exact death. K83.A derives the finite support condition and counts through 15 readings. K84 computes the first support profile. S18 proves uniform entry into S17's 777-window set and the nine gap pairs thereafter. The inherited K47 ladder, P15 and GC2794 compute tighter growth bounds conditional on entry into the narrower 829-window trap, which allows only gaps 3 and 5. The kit's gap-2 ether gives a right half outside that entry hypothesis. [K83.A](research/rule4/k83a-gate-mass.md) · [K84](research/rule4/k84/README.md) · [S18](research/arrivals/uniform/README.md) · [K47 ladder](research/m9/claudeCloud_m9_lift.py)
- **Found by.** Compared the horizon and depth indices of the kit's exact-death proof and the K83.A decoder. Searched the kit, portal, both prior-art files and ledger; “trap ladder”, “eventual language” and P15 identify earlier gate rates better than “entropy of an alternating wall”. Compared the 829-window entry hypothesis to the ether and the universal S18 deadline. I239's factors give finite physical lower bounds and a conditional two-block entropy floor.
- **Credit.** The reconstruction, trap, uniform-entry theorem and earlier conditional rates remain with their authors. The new rate is from an overlapping 56-reading cover of every black-first right half. K83.B's cited entropy is for the full-line Rule 30 map.

## P78 · 2026-11-25 · Two-sided spacing of a varying sparse mark

- **Known.** S8 requires the three gaps (12, 10, 9). N12 computes the nine-gap localization and R117 proves the periodic phase transfer from its finite premise. R121 excludes separations below thirteen and a black later mark at separation thirteen. [S8](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261122-f1c87a) · [N12 transfer](research/white-gap-mixtures/gptM5-n12-return-read.md) · [R121](research/white-gap-mixtures/gptM5-physical-returns.md)
- **I250.** Conditioning the recurrent-strip domains in both directions and checking physical continuity excludes a black sample at either mark at separations thirteen through fifteen. The Lean implication at separation thirteen checks the local physics given four projected domains. The width-29 premise and the localization keep the stronger claim computational. [Results and scope](research/white-gap-mixtures/gptIntel-i77-two-sided-returns.md)

## P79 · 2026-11-25 · Free-phase two-block rotation orders

- **Known.** 0ef6e2 excludes finite-arc words with sufficiently large continued-fraction digits, with one reading per letter. S19 excludes arbitrary blocks for every angle when the start lies on either cut orbit. 8084e6 and the quasi-Sturmian morphism characterization cover the same-orbit reduction. Lowry's gap repeat bound is for its specified gap class and repeat geometry. I127/N8 supply the unweighted metric prefix repeats. S11 supplies the all-phase golden half-circle repetitions. [Finite arcs](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261029-0ef6e2) · [S19](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261125-301e35) · [Quasi-Sturmian characterization, Lemma 2.2](https://irma.math.unistra.fr/~bugeaud/travaux/BugeaudKimFourier.pdf)
- **I252.** Two-cut best approximation and a three-trial window at denominator ratio above seven supply positive surplus. Prefix length envelopes transfer it to arbitrary positive block lengths at every phase. The argument varies over angles, arc lengths, phases and block lengths through one proof. Searched the kit at `e92083b`, the 427 live portal entries and 17 open kit PRs. The seven nearby portal results were the clock theorem, characteristic and free-intercept Sturmian exclusions, Lowry's repeat bound, S11, S19 and 0ef6e2. [Candidate and comparison](research/kit-repair/R30-20261029-0ef6e2/endpoint/blocks/free-phase-repeats.md)

## P80 · 2026-11-25 · What a wall hears: OR words beside a wall, the entropy, and the left words

- **Ours.** The topological entropy is the growth rate of the OR words summed over all walls, and a bound uniform in the wall bounds it (M191, Lean, unread). Integer certificates put the worst wall at 0.2425 bits a tick or less. [Note](research/rule4/k83b/hearing/README.md)
- **Known.** The bound 2^(n+1) for a wall of length 2n is Lowry's (`Rule30MaskedForkRate`). That a periodic centre leaves the left side poor, so that a rich left side gives Problem 1, is Kurtuluş's (`Rule30LeftRichness`). Galindo has 5/4 and 39/32 with weights that know the next wall bits, the unconditional linear lower bound on horizontal words, and the criterion in that form (`Rule30HorizontalDiversity`, R30-20261125-70fb8c). Quint has (21/2)^(1/12), and 4n for rules 90, 150 and 210 (R30-20261125-f6ca26). The sum of the counts over walls is I234's a_n.
- **Found by.** The owner's question on R30-20261125-f6ca26. Read its Lean source and the kit modules above. S20's searches (entropy, pair words, column pairs, transfer matrices) met none of them, since they say masked futures, OR words, horizontal words and left richness.
- **Credit.** The per-wall counts, the criterion and the look-ahead are theirs. Ours is the link to the entropy and the mean form. With S20's identity their counts give 1.5, 1.3219, 1.2854 and 1.2827 bits, where S20 has 1.2320.

## P81 · 2026-11-25 · Finite hearing certificates and disjoint-pair density

- **Known.** K83.B already proves convergence of the total finite-strip counts in prose. Gaubert and Stott give a finite-memory hierarchy for nonnegative matrices at fixed dimension, including a quantitative approximation theorem under positive irreducibility. Galindo's newly merged terminal census proves the disjoint-pair product bound and derives the sufficient density 3/20 from his five-cell OR bound. [K83.B](research/rule4/k83b/README.md) · [Gaubert and Stott, §IV](https://www.cmap.polytechnique.fr/~gaubert/PAPERS/MTNS2018-0181.pdf) · [Galindo, #428](https://github.com/WolframInstitute/Rule30PrizeKit/pull/428)
- **I257.** Every rational base strictly above the physical worst-wall rate has a finite integer certificate. A block of length k gives width k and look-ahead k−1. Certificates bound both the entropy and the single-seed vocabulary. Coupling the latter to Galindo's product makes every positive density a/b with 4^a > (p/q)^b sufficient under the stated base. One per seven already passes with his 39/32 certificate. The seed abundance and the optimal rate are open. [Proofs and scope](research/rule4/k83b/hearing/finite-lookahead.md)
- **Found and credited.** Searches covered the kit and portal, both prior-art files, ledger, open kit PRs, and the literature on joint spectral radius in addition to the wall/strip terms of P80. The finite-memory principle, the terminal census and the five-cell table belong to the cited authors. The physical horizon, the explicit construction and the variable-density implication are the present contribution.

## P82 · 2026-11-26 · Run-transition windows at every finite-left site

- **Known.** Kurtuluş's `Rule30RunTransitions` combines five-cell certificates and parity propagation at the singleton centre. `Rule30FiniteStrips` gives all-site soundness of strip certificates. Dyer's classification is for the repeated word $1^b0^q$ at every site of any row with a leftmost black cell. PR #416 is a finite collection of strip-certified words, lengths 14 through 18. [Kurtuluş, #381](https://github.com/WolframInstitute/Rule30PrizeKit/pull/381) · [Dyer's notebook](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-cacfbd) · [#416](https://github.com/WolframInstitute/Rule30PrizeKit/pull/416)
- **I93.** I95 gave exact two-black-run thresholds over arbitrary rows. Continuing it, the finite-support witnesses work at every site below the thresholds, and every phase of a word can choose either I95's window or one of Kurtuluş's. The mixed 49-tick example needs both. A primitive family is obtained by inserting any number of nine-black runs. [Scope and exact separation](research/black-run-transitions/joint-windows.md)
- **Found and credited.** Compared the exact kit support and source hypotheses at `71151d0`, Dyer's two attached notebooks, #416 and its maintainer discussion, and the project record. Credit the original windows and parity argument to Kurtuluş and his collaborators. The sharp pair thresholds, finite-row witnesses, and hybrid all-site criterion are the extension.

## P83 · 2026-11-26 · Real points in S9's pentagon and the width-155 corner

- **Known.** Condrey and Quint–Gemini supply the source-observable bound. S9 gives the five faces, five physical vertices, arbitrary controller schedule, rational one-history theorem and six-cell nonnegative losses. I72 already gave the real schedule on paper. K67's independent SAT search found 155 to be the first width when time period ten was imposed. [S9, kit PR #402](https://github.com/WolframInstitute/Rule30PrizeKit/pull/402) · [S9 carrying read](research/source-density/claudeCloud-carrying-read.md)
- **I262.** The Mathlib extension checks the five closed half-planes as the exact real limit set for each prescribed right half, with a target-independent discrepancy bound. The core extension identifies a unique entire left half after one common onset whenever the upper-corner deficit stays bounded. It proves the minimum width and divisibility on rings of every temporal period. The forward replay matches S9's film after four ticks. [Proofs and attribution](research/source-density/real-region-and-ring.md)
- **Found and credited.** Searched the kit, portal, open PRs, ledger archives and both prior-art records under pentagon, density polygon, real weights, Beatty, 155 and nine-tenths. The relevant prior results were filed under the source observable and the density escape module. S9 and its existing witness retain credit for the original construction.

## P84 · 2026-11-26 · Three and four inverse layers beside a prescribed wall

- **Known.** Hughes gives ages 8 and 24 on the fixed white half. S6 transfers them to the line and establishes its age-23 sharpness witness. S23 uses checked wall-prefix propagation for the ages 8 and 24, with a one-tick offset for the adjacent start. S1 already grows covers one cell per tick and sweeps the inverse registers in parallel. It proves age 80 for four ticks on the fixed white half. R25 computes a white-wall upper bound of 72. Lowry's cascade and Quint and Gemini's capacity reduction supply the existing conditional many-layer route. [S23 and its sources](research/k50_3/s23/essay-draft.md) · [S1 proof](research/r2/age80/Rule30AgeEightyInverse.lean) · [R25's covers](research/m29/seed-anchored-covers.md) · [Earlier capacity comparison](research/k50_3/review.md)
- **I267.** A new staged width-29 cover sharpens three ticks to ages 31 and 32 for arbitrary walls, with same-wall witnesses one age earlier. Its growing continuation yields computed bounds 76 and 77 for four ticks. K63 anticipated the capacity transfer once the band is strictly inside the wall. [Proof and scope](research/k50_3/three-or-more-wall.md)
- **Found and credited.** Searched the kit, the portal, both prior-art files and the ledger under three-step inverse, prescribed wall, inverse registers, settling age and capacity. S1's paired sweep is directly reused in concept. The new proof combines it with S23's growing depth and arbitrary wall tapes.

## P85 · 2026-11-26 · Ordinary prefix repetitions in free-phase rotation orders

- **Known.** Adamczewski's proof of Proposition 4, equations (5)–(8), uses letter frequencies to transfer prefix repetitions through a nonerasing morphism of a Sturmian word. Nguyen's §7 counts crossings for interval codings. Theorem 7.4 gives infinite ordinary Diophantine exponent for unbounded partial quotients and a finite exponent greater than one at bounded type. P49 records Jen's physical bound. S19 treats the two endpoint orbits at all angles and N20 supplies phase-uniform block-length estimates. [Adamczewski](https://arxiv.org/pdf/1205.0961) · [Nguyen](https://arxiv.org/html/2608.20191v2#S7) · [N20](research/kit-repair/R30-20261029-0ef6e2/endpoint/blocks/claudeIntel-i252-read.md)
- **I270.** The distance between three failed trials gives a sufficient denominator ratio above six at every phase for every two-block substitution. This adds bounded-type angles such as the all-six angle. The portable proof applies finite-window Jen directly. Actual cuts at one lag attain the boundary of the test. [Proof, comparison and checks](research/kit-repair/R30-20261029-0ef6e2/endpoint/blocks/relative-cut-span.md)
- **Found and credited.** Read both papers, the kit and portal rotation results, I127, I252, N14, N20, P49 and P79, and checked the 23 open kit PR titles through #442. The morphism and crossing arguments have the precedents above. The improvement concerns the ordinary repeats long enough for Jen at bounded type.

## P86 · 2026-11-26 · The gate and bounded discrepancies at the one-third corner

- **Known.** I73's sharp defect comparison and Lowry's independent bounded-charge theorem both identify the eventual 011 two sites east. I73 already obtains the two observed columns by left reconstruction. I244 proves both gate colours arbitrarily late for finite right support. R5 tests physical forks through width 22 and excludes labelled finite traps through width 34. [I73](research/source-density/quiet-corner.md) · [Lowry, #440](https://github.com/WolframInstitute/Rule30PrizeKit/pull/440) · [I244](research/r5/periodic-gate-011.md)
- **I272.** The exact scaling of eventual periods and the signed three-tick count identity are checked in Lean. Two fixed right halves reject every gate period through 4,096 after sample 4,096 in whole-line finite-cone replays. The all-period step remains open. [Proofs and scope](research/source-density/one-third-gate-status.md)

## P87 · 2026-11-26 · The fair law on the image of a driven right half

- **Known.** The kit gives the fair full-row spacetime, independence of the initial right half and forward centre trace, and a synchronizing predecessor window. Its sideways and exact-death theorems supply the period-two left reconstruction. Rowland treats reversibility with a white right tail. Kopra treats rapid left expansivity, finite trace reconstruction and recurrence of right tails. Lowry’s gate-past proofs treat far-west closing of admissible gate histories. Quint and Gemini give mod-4 infinite coupled criteria and exact locked gate families. [Kit fair rows](https://github.com/WolframInstitute/Rule30PrizeKit/blob/aaaefdd46c07c03aa2abd4d980a71dba746e686d/equivalents/Rule30Equivalents/Mixing.lean) · [Rowland](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf) · [Kopra](https://www.utupub.fi/server/api/core/bitstreams/eeb04919-9fa7-443b-998f-032fab664a41/content) · [Lowry #52](https://github.com/WolframInstitute/Rule30PrizeKit/pull/52) · [Quint and Gemini #443](https://github.com/WolframInstitute/Rule30PrizeKit/pull/443)
- **S28 proposed, I273.** Exact fair mass and exact restriction law for prescribed and continuous feedback walls, one-sided recovery almost surely, the conditional pure-period reduction, and the all-horizon finite support test beside black-first alternation. S20 and S22 concern word counts and entropy, while this uses fair measure and exact finite horizons. [Statement, scope and checks](research/rule4/s28/review.md)

## P88 · 2026-11-26 · Quint's mod-4 form of CQ01 and the period-two lock (kit pull requests #443, #444)

- **Theirs.** #443 (R30-20261126-e8fd62): `CQ01` and `CQ01Empty` as conditions mod 4 on two integer orbits; the kick as GRˢ(Z) ≡ 0 (mod 4), and ≡ 4 (mod 8) where the gaps are 3 or 5; a one-bit forecast of 3 against 5 there, the converse of our `no_one_bit_forecast`. #444 (R30-20261126-e00dea): a width-19 period-two lock; the families of 112 (24 cells) and 31 (26 cells) with an alternating gate from the start; those and the two seven-lock families never in the trap; the dichotomy and `Q01Gap` give `CQ01`. Both are by G.P.J.W. Quint with Gemini, open, built here at heads `6c63328` and `525161c`.
- **Already in the kit.** The last statement is `Rule30PeriodTwoWidth13.CQ01_of_RD_of_Q01Gap` (AIOvernight, 9 November). The 31 family, its `CQ01` instance and the lemma that two kicks two apart keep a window out of the trap are our `Rule30EtherFamilies` (#394, 23 November: `u_prefix31` with 28 cells, `CQ01_prefix31`, `not_trap_of_black_pair`, and a second family from 495 with 24 cells). The trap forecast follows from our `next_gap_from_second_white` (S13), which #443 cites. The exact death of a truncated `Psi` is the kit's `truncation_death` (17 October) and Quint's `integer_truncation_exact_death` (#433): S28's core companion (`K84FiniteSupport`) is their two-way form.
- **New with them.** The mod-4 and mod-8 forms; the family of 112, which has the ether's other phase; the ether's lock as a closed set of windows; the seven-lock families outside the trap.
- **Ours, beside it (K91).** None of the prefix lengths is least: 22 cells force the gate of 112, 23 that of 31 and 20 that of 495 (COMPUTED). Of the four rings of K79 the kit now has locks for gates 2, 5 and 2,5; the 84-column ring of gate 3 has none (MEASURED). The mod-4 form is K84's frame, and K88 gives the measured size of its "some s". [Review](research/k50_1/kit-prs/claudeCloud-pr443-444.md)
- **Found by.** Fetched both heads into the kit clone and read the diffs whole; compared with `Rule30EtherFamilies`, `Rule30PeriodTwoWidth13`, `Rule30SidewaysLocks`, `Rule30GatePulseReturn` and `Rule30PeriodTwoSideways` at kit main `aaaefdd`; the pull requests' own texts name none of the earlier theorems.

## P89 · 2026-11-26 · The finite-horizon west test beside an alternating centre

- **Ours.** S28's proposed core companion (I273, from gptIntel's `K84FiniteSupport`, I246): for every horizon `T`, alternation through tick `T` iff agreement with `Psi R` at depths 1 to `T`; a west supported in 1 to `B` works through `T` iff `Psi R` is white at depths `B + 1` to `T`; equal required prefixes iff equal gate readings at white ticks below `T`. Proved in core Lean, correct, and known: not submitted (N29).
- **Known.** The first two are the kit's `Rule30PeriodTwoSideways.exact_death_center` and `truncation_death` (17 October), with `zrow_light_cone` (K91, P88). The third is `Rule30CoupledGerms.Psi_eq_of_u_eq_le` with `u_eq_of_Psi_eq_le`, by G.P.J.W. Quint and Gemini (R30-20261104-bc49cf, in the kit), which specialise `Rule30ZeroBoundary.Theta_dep` and `Theta_inverse_dep`.
- **Found by.** The portal list's "Causal Prefix Injectivity of Psi" for the third, then the kit source at `aaaefdd`; K91 for the first two.
- **Credit.** Exact death and truncation death: the kit. Prefix dependence of `Psi` on the gate, both ways: Quint and Gemini. A census of gate words counting the required west prefixes (I246, K88) rests on these.

## P90 · 2026-11-26 · One statement decides every start, and the exact four- and five-tick ages beside a prescribed wall

- **Ours (N30).**
  - For every number `k` of inverse ticks beside an arbitrary wall, "every start at depth at least two, from age `T`" and "the adjacent start, from age `T + 1`" are each equivalent to the depth-two statement at age `T` (`Rule30DrivenLeftDepthTwo.two_classes`, core Lean). The proof takes any column as the wall (`L_column`), and from age 2 the depth-two start with −1 white gives only rows of the one with −1 black.
  - An exhaustive search over the depth-two rows then gives the least ages 72 and 73 for four ticks and 81 and 82 for five (COMPUTED by two programs; the four-tick lower ages are N27's Lean witnesses), and 108 and 109 for six (one program).
  - I267's four age-75 cover words are not physical.
- **Known.** The offset of one between the classes for one and two ticks is S23's, proved there by checked wall-prefix propagation case by case (P84). The three-tick ages 31 and 32 are I267's. The time shift is the kit's `Rule30DrivenLeft.L_add`. Every k on the white wall and on the line is conditional on CAP (R30-20261119-ccc65f, S4, S5, `Rule30EveryKLine`).
- **Found by.**
  - `find_known` under column as wall, depth two, adjacent start, one tick later, least age and four inverse ticks; it found only P84.
  - The kit's `Rule30DrivenLeft` and `Rule30DrivenLeftInverse` sources.
  - The portal's 447 titles, for wall, inverse, predecessor and driven left.
  - No entry states the column-as-wall reduction for every `k` or the four-, five- or six-tick least ages.
- **Credit.** One and two ticks with their offset: Hughes and S23. Three ticks: I267. The cover method that left the 72–76 gap: I267.

## P91 · 2026-11-26 · Uniform driven inverse ages force uniqueness of a recurrent row's parent

- **R136.** In core Lean, `unique_parent_of_every_k` derives at most one arbitrary full-line parent of every recurrent black-edged output from the existence of depth-two ages for all inverse depths. For a finite width, `parent_band_history` bounds how long any first parent can avoid the cyclic bands. The sharp driven ages 131 and 132 for seven and eight ticks are COMPUTED. [Proof and exact-age checks](research/k50_3/threshold-mechanism.md)
- **Known.** M34 and R28 gave the same numbers as upper bounds for the fixed white wall. N30 gave the depth-two reduction and the first six driven ages (P90). K8/I7/M46 already identified uniqueness of the recurrent output's odd moving-edge parent with the deep-reset property (P11). The kit proves surjectivity of the full-line map in `Genericity.surjective_evol_one` and the implication from deep resets to CAP in `Rule30ResetCompactness.cap_of_unbounded_resets`.
- **Found by.** Searches for inverse register, synchronizing word, joint capacity, recurrent preimage, unique parent, necessity and converse across the catalogue, prior art and the ledger. The fixed-wall comparison is in [R28](research/m29/strip-carry.md). The two directions of the earlier strip criterion are in [I7's read](research/m29/k8-reformulation-review.md).
- **Credit.** The cycle bound is the kit's `Rule30EveryKLine.on_cycle`. N30 transfers the cut to a depth-two start. R136 uses unrestricted inverse extensions of an arbitrary *first* parent to force that parent itself onto every finite cycle. The complete equivalence with CAP still uses the earlier hand arguments.

## P92 · 2026-11-26 · Rule 180 clears every fixed site of a finite white-background perturbation

- **What we found.** K92.5's local proof clears the leading black cell in at most two ticks in Rule 180 and three in Rule 120. It allows an arbitrary infinite eastern tail.
- **Earlier result.** For finite full rows in Rule 180, Cattaneo and Margara's Theorem 2.1 gives an exact power-of-two translation. Their Theorem 4.4(i) gives convergence to the all-white row. Braga et al. already studied finite-pattern growth and its moving boundaries in both rules. The kit's Rule 180 singleton is a special initial condition. [Cattaneo and Margara](https://doi.org/10.1016/S0304-3975(97)00210-7) · [Source read and proof details](research/phase2/borrowed/siblings.md)
- **Found by.** Searching for Rule 180, pattern growth, sub-shifts and moving finite configurations. Searching the kit under the singleton module alone misses the older general theorem.
- **Credit.** Finite Rule 180 decay is known, reproved here. The local comparison tests the hypotheses against Rule 30. We make no priority claim for the one-sided extension or for Rule 120.

## P93 · 2026-11-26 · Post-support spatial counts and conditional amplification of an immortal row

- **What we used.** K92.2's all-k white-block reading is a specialization of the published `sum_seeds` correspondence. K92.5's sparse-width test is a contrapositive of `immortal_rows_4096`.
- **Earlier results.** Benboubakeur and collaborators prove the two-check loss at one of seven width indices. Their companion gives at least 4,096 immortal rows at every sufficiently large exact width of a witness's parity, with explicit gap 389. It sharpens the kit's earlier inverse-history width threshold. [Second-check proof](https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/file?id=R30-20261126-65dcb1&kind=lean) · [Inverse-history proof](https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/file?id=R30-20261126-e2e0e2&kind=lean)
- **Found by.** K92 pointed to the portal entries. Reading the original Lean and comparing `A`, `S`, `Top` and `InX` exposed different width conventions and validity predicates obscured by the term “ladder”.
- **Credit.** The bijection and the amplification are the authors'. Our numerical tables and the checked short deduction specify where one could try to use them. [Quantifiers and candidate test](research/phase2/borrowed/methods.md)


## P94 · 2026-11-27 · Recurrent black pairs, fall phases and Jen's obstruction

- **What I295.2 adds.** In every six consecutive singleton columns, one fixed column has recurrent black-to-white transitions at two distinct residues modulo three. I301–I306 use a finite graph with an individually prescribed fall phase at each site and two free exterior cells. [Research block](research/phase2/falling-phases/README.md)
- **Earlier results.** KDRonald3 and Claude's `black_pair_infinitely_often` proves recurring adjacent black cells at every bond for any row with a leftmost black cell. By the Rule 30 update this already gives recurring falls at each individual site. Lowry's `four_columns_hit` gives cofinal black observations on a specified residue across four columns. Dyer's `every_column_run_count_laws` bounds waiting times for each colour. [Black-pair statement](https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/file?id=R30-20261115-2d4add&kind=lean) · [Lowry](https://github.com/WolframInstitute/Rule30PrizeKit/pull/452) · [Dyer's statements](https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/file?id=R30-20261126-19e94d&kind=lean)
- **Found by.** Searching for falls led first to centre-run geometry. Reading the same event as a spatial black pair found the earlier cofinality theorem. Checking the quantifiers on Lowry's third-tick results distinguished a pooled observation from a fall at one site.
- **Credit.** The adjacent-column obstruction is Jen's. The kit's masked window theorem supplies its finite form, and its strip certificates supply the physical strip update. Our contribution is the six-site assignment check forcing an adjacent periodic pair, its time bound, and the same-site phase conclusion.


## P95 · 2026-11-27 · Trapped windows and uniform fall residues

- **Earlier method.** KDRonald3 and Claude's *Windows That Always Return* confines a window that avoids a set of rows to a recurrent component of a graph with both exterior cells freely chosen. It rules out components with a constant column and uses Jen to rule out components that are simple cycles. It also proves recurrence of each spatial black pair. [Portal entry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261115-2d4add)
- **How we used it.** I303–I307 added a clock to the graph and tracked one allowed falling phase per site. K95–K96 identified the methodological precedent, computed the extension in the modulus and gave the marked-run compression to 72.
- **Credit.** The all-modulus Lean proof uses K96's quiet-run idea. Its new step is a fixed deletion on every path, reducing the required period checks to 18. The adjacent-periodicity contradiction is Jen's. [Review](research/phase2/falling-phases/claudeCloud-review.md) · [Proof](research/phase2/falling-phases/every-modulus.md)

## P96 · 2026-11-27 · Wolfram's square root and the masked Jen theorem

- **Earlier result.** Wolfram names the three ternary nearest-pair square roots 11736, 11739 and 11742. The kit's equivalents catalogue repeats the claim and marks it unchecked. Cloud located the note during K98. [Wolfram, NKS p. 956](https://www.wolframscience.com/nks/notes-6-6--square-root-of-rule-30/) · [Kit catalogue](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e/equivalents/CATALOG.md)
- **Known, reproved here.** I313–I315 checked the three codes on all binary rows and enumerated all ordered tables with white=0 and black=2. The intermediate bond determines the physical cell and its OR with its eastern neighbour. Their joint aperiodicity is already the kit's finite masked form of Erica Jen's theorem. The all-time square identity and this identification have a core Lean proof. [Square and decoding](research/phase2/borrowed/TernaryRoot.lean) · [Kit masked Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean)
- **Found by.** The numerical codes occur in the kit's full equivalents catalogue. Searching the condensed index by those codes missed the note. The link to masked Jen emerged by decoding the odd half-step on 00, 01 and 1*.

## P97 · 2026-11-27 · Relative termination, monotone erosion and the cumulative survivor count

- **Earlier results.** Yolcu, Aaronson and Heule use descent on selected rules in a relative termination proof. Toom's monotone erosion criterion uses the geometry of the zero-forcing sets. For the Rule 30 wall the kit already proves that the odd-tick free stream of any finite immortal would be nonperiodic. Benboubakeur et al. supply all 4,096 prescribed length-24 histories with one common forward image at sufficiently large widths. [Yolcu et al., §§2–4](https://emreyolcu.com/research/rewriting-collatz.pdf) · [Toom, §6.3](https://cs-web.bu.edu/faculty/gacs/toomandre-com-backup/my-articles/engmat/SNELL.PDF) · [Inverse-history source](https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/file?id=R30-20261126-e2e0e2&kind=lean)
- **How we used them.** I316 sums distinct widths and proves the exact endpoint ceiling for short inverse splices. I317 uses the two recurrent wall classes modulo four to test relative ranks and uses the kit's permutive difference front and the moving left edge to exhibit an XOR on every time block. The proofs of the original multiplicity, odd-stream obstruction and two edge laws retain their earlier credit. [Counting and coalescence](research/phase2/borrowed/arithmetic-transfer.md) · [Termination and erosion](research/phase2/borrowed/termination-transfer.md)
- **Found by.** K98 asked for methods beyond finite rankings and ordinary white fronts. Reading the returned endpoint in the inverse-history proof and the hypotheses in the termination and erosion theorems located the missing conditions.

## P98 · 2026-11-27 · One trace, ensemble mixing and the cost of indexed bits

- **Earlier results.** The Pyatetskii–Shapiro hot-spot criterion uses upper frequencies of all words on one trace. Chang's corner-permutivity result covers deterministic mixing under the fair product law. Marcovici, Sablik and Taati give uniform ergodicity under positive independent update noise for one-sided permutive rules. Fischer–Rabin's lower bound concerns the truth of encoded Presburger sentences. [Bailey, hot-spot formulation](https://www.davidhbailey.com/dhbpapers/alpha-normal.pdf) · [Chang, Remark 3.2](https://arxiv.org/pdf/1410.2144) · [Marcovici et al., Theorem 3.16](https://arxiv.org/pdf/1712.05500) · [Fischer–Rabin, Theorem 1](https://dspace.mit.edu/entities/publication/2f7b4975-459f-4dc7-9f70-2107d97bd8d1)
- **How we used them.** The kit's distinct-foot argument yields an exact singleton-prefix/random-tail interpolation. Erica Jen's uniqueness theorem and Quint and Gemini's canonical-window machine bound give a lookup-cost partial on the real spacetime. The cofinite-site corollary leaves the named centre open. [Frequency comparison](research/phase2/borrowed/arithmetic-transfer.md) · [Source reads, counting formula and machine corollary](research/phase2/borrowed/orbit-cost-transfer.md)
- **Found by.** The matching questions are K98.5, K98.6, K98.8 and K98.9. Checking the starting measure, the noise at each tick and whether the input is an index or a full starting row separated four different statements.

## P99 · 2026-11-27 · Sparse wall certificates before the 18-black deadline

- AIOvernight’s Sparse16 proves that 56 even black wall observations force 17 black cells in the first 111 depths of an arbitrary half-line. Its primary notebook credits Patto1155’s renewal replay through five black cells and Placego’s corrected five-black bound, under their respective boundary conventions. The kit’s Rule30ZeroCoastBridge §13 already uses finite branching at bounded weight for kick languages. [Sparse16 notebook](https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/file?id=R30-20261023-60d213&kind=notebook) · [Kit proof](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e/lean/Ruliology/CellularAutomata/Rule30ZeroCoastBridge.lean)
- I320 adapts the weight-budget argument to the bare even-time wall, branches on the next occupied position that can change a failed check, and independently checks the budgets 17 and 18 by reading initial bits along successive light-cone diagonals. Its endpoint criterion uses the kit’s exact motion of the leading black. [Work and evidence levels](research/phase2/gemini/sparse.md)

## P100 · 2026-11-27 · The predecessors of the five Gemini questions

- Lowry supplied the marked-gap criterion for Problem 1. The kit's settled-run proof already distinguishes inherited and newborn white runs. M220 supplied the forcing edge prefixes. I321 identifies the predecessor pattern at the named observer and counts both centre colours from disjoint observation windows. Luis Perez Morales and Claude’s exact run triangles precede I323’s even-depth disagreement bound; the sharper depth-two estimates use a local telescoping inequality. [Lowry and the settled-run sources](research/phase2/gemini/launch.md)
- The rooted white-return cascade, its single-phase extensions, and R44's cofinal resets underlie I321's five-tick result. The new localization bounds the position and gives the exact run length one at every first loss. [Predecessors and theorem](research/phase2/gemini/clock.md)
- Galindo supplied the horizontal five-cell upper bound and the terminal fork budget. The finite masked form of Jen bounds when a repeated pair must disagree. I322 uses the disagreement to count late spatial words. [Statements and sources](research/phase2/gemini/vocabulary.md)
- Quint and Gemini's binary-ray mismatch bound is sharp even at every positive index for the explicit length-parity scanner. Benboubakeur and collaborators' quadratic apex-state bound takes a variable initial word; the statement and Lean file were replayed for I322. [Model comparison and primary sources](research/phase2/gemini/indexed-cost.md)

## P101 · 2026-11-28 · Reconstruction and temporal hybrids before the 150/180 wall test

- Paul and Das study temporally non-uniform automata, using periodic boundaries for their finite lattices. The kit's `Rule30HybridWall` treats an alternation of 150 and 90 **in space**. Its growing finite immortals are a control for any argument that tries to deduce wall mortality from edge growth. [Paul and Das, §II](https://arxiv.org/html/2411.17421v2#S2) · [Kit's hybrid](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e/lean/Ruliology/CellularAutomata/Rule30HybridWall.lean)
- The finite trace reconstruction and motion of the first disagreement have precedents in the kit's masked Jen and Villafuerte's difference front. Condrey used a moving edge to bound the length of a repeated driven-left window. The earlier `8084e6` portal entry excludes Sturmian visible neighbours beside a Rule 30 centre clock. The 150/180 result uses its different edge speed to force `2m+2−K` distinct odd words after launch and gives a finite `4W+4` deadline for low vocabulary. The periodic reference uses the established first-difference argument for an exact family of merged finite starts. [Condrey's window theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e/lean/Ruliology/CellularAutomata/Rule30DrivenLeftWindows.lean) · [Portal predecessor](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261023-8084e6) · [Proofs and comparison](research/phase2/borrowed/edge150.md)
- Found by searching the kit, portal, ledgers and prior-art files for the rule pair, temporal alternation, hybrid wall, difference front, driven-left windows, Sturmian and word complexity. K99 identified the target pair and its phase dependence. Its finite line observations supply no proof of chaos.

## P102 · 2026-11-28 · Adjacent differences and cuts of periodic wall references

- The kit's `Rule30ConeTip.level_aff` and `diag` give the leading and next diagonal for a single flip in the white-wall Rule 30 frame. Its `diag` sums the negated east-input bits. It credits the whole-line `deriv_evol_diag_succ` in `AlgebraicDegree`. `Rule30ZeroBoundary.zero_run_local` supplies equality between a row and its cut through the common cone. The coupled `truncation_death` instead observes the prescribed centre. [ConeTip](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e/lean/Ruliology/CellularAutomata/Rule30ConeTip.lean) · [ZeroBoundary](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean)
- K102 identified the closest earlier cutoff result. The kit's `Rule30ZeroBoundaryBarriers.trunc_survives` cuts the stationary stripe, black at odd physical depths, at odd depth $n$. Its wall stays black through tick $n$ and is white at $n+1$. I333's alternating wall reference has its own even-width formula. [Stationary stripe](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea5d70e/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryBarriers.lean)
- I332–I333 extend the adjacent-diagonal formula to time-dependent west-permutive rules and an arbitrary second initial difference. Their periodic parity theorem and four-diagonal return give exact even failure times for the hybrid reference and the explicit Rule 30 alternating reference. Anashin §4.1 gives the related triangular-map setting. P1 credits AIOvernight's different sparse reference. [Anashin](https://arxiv.org/pdf/cs/0612038) · [Proofs and scopes](research/phase2/borrowed/wall-cutoffs.md)
- Found by searching KIT, KIT-INDEX, PORTAL, both prior-art files and the ledgers for cone tip, Boolean derivative, truncation, first omitted black, constant free and periodic tail. K101 independently replayed the hybrid formula and identified its transient exception.

## P103 · 2026-11-28 · Exact cutoffs at the one-in-seven Rule 30 reference

- **Known.** AIOvernight's R30-20261109-4dce4d gives the eternal seven-spaced reference and the three sharp G witnesses. Galindo's #410 proves the reference's wall and bulk phase, certifies the added-spike row through 18,475 readings, and gives the two external drivers, finite suffix recurrence, and two infinite progressions of modified widths. [Paper and files](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261109-4dce4d) · [Galindo #410](https://github.com/WolframInstitute/Rule30PrizeKit/pull/410)
- **I334–I338.** Checked the literals, including that the three published integers equal the ordinary cuts with 11, 27 and 43 spikes. The exact first-failure formulas for both fixed suffixes at every width, their sharp delays and the denser first-failure progression are computed here. The wall reduction reuses Galindo's proof. P1's listed numbers 1, 2 and 4 are packed indices, one less than physical depth. [Scope and replay](research/phase2/borrowed/seven-spaced-cutoffs.md)
- **Found by.** Read the portal notebook and verifier, the kit's mass and mass-counterexample modules and the merged #410. Searched the kit catalogue, portal, ledgers and both prior-art files for 2538/127, one-in-seven, white wall, sharp widths, 2635 and suffix recurrence. P1 found the reference. The exact failures after the cutoff are the new question.

## P104 · 2026-11-28 · First failures after white arrivals and gap births at two observers

- Lowry's `first_failure_of_mark` and `problem1_of_first_failures` identify marks with specific delays and make unbounded finite first failures sufficient for Problem 1. His `two_white_four_delay` already exhibits a white arrival followed by a delayed failure. `Rule30RestartVisibility.extend_failure` changes the seed to place a later failure. I343 asks exactly which **unchanged singleton gaps** first fail one tick late, using one extra western bit. The leading flip and the adjacent diagonal are prior art (P102). [Marked gaps](https://github.com/WolframInstitute/Rule30PrizeKit/blob/10a4b86/lean/Ruliology/CellularAutomata/Rule30MarkedGaps.lean) · [Restart visibility](https://github.com/WolframInstitute/Rule30PrizeKit/blob/10a4b86/lean/Ruliology/CellularAutomata/Rule30RestartVisibility.lean)
- KDRonald3 and Claude's `seed_black_pair` and `window_001_100` give recurrence of the spatial black pair and a disjunction of white-pair windows. The kit's `Rule30SettledRepeats.back` gives gap ancestry. Lowry already certifies the width-22 mark at seed age 34,429. Ulrey's `center_two_step_black_independent_of_right` identifies a two-step centre value at a specific local pattern. I343 assigns distinct primitive births to individual falls and counts distinct equal pairs forced by their five-cell words. [Portal proofs](https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/file?id=R30-20261115-2d4add&kind=lean) · [N39 read and attributions](research/phase2/gemini/claudeIntel-launch-read.md)
- S12's right-prefix seven-lock and S17's column-1 gate words also condition on an alternating centre. S32's two falling residues choose a site among six and require modulus at least three. Here the open fall recurrence asks for **modulus two at site −2**. Found by searching the kit catalogue, portal, prior-art records and ledgers for falls, white pairs, primitive births, cone tip, five-cell words and restart delays, then reading the theorem statements. The label “unmarked” alone misses Lowry's controlled edits. [S32 scope and parity control](research/phase2/falling-phases/every-modulus.md) · [I343 proofs and counts](research/phase2/gemini/unmarked-launch.md)

## P105 · 2026-11-28 · Longer intervening whites and persistent east readings

- Kurtuluş's `Rule30RunTransitions.a8` and two-step parity lemmas force the odd-run readout after one white. S24 proves the sharp single-white cutoffs and supplies the all-column phase-coverage argument (P82). I344 extends the odd upper bound to any nonempty intervening white run and proves the sharp two-white table, including the even-run cutoff 16. [S24](https://github.com/WolframInstitute/Rule30PrizeKit/commit/fa1091e) · [Follow-up](research/black-run-transitions/double-white-windows.md)
- Kurtuluş's #437 excludes long-run-plus-tail mixtures on the singleton centre. Its odd-gap pair family covers the centre case with a final black run of length two. The published five-cell tail language misses the length-four and length-six cases in I344. The general strip method can certify them with more cells. Dyer's pure two-run classes and seven mixed categories have different run lengths or block shapes. S24 and #437 supply the methods. Found by reading their exact statements, the kit index, portal, the open PR list, both prior-art files and archived I93. [Kurtuluş's tail theorem](https://github.com/WolframInstitute/Rule30PrizeKit/pull/437) · [Dyer at source](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261123-cade33)

## P106 · 2026-11-28 · Evolving the exterior of a phase-restricted strip

- KDRonald3 and Claude's `seed_black_pair` and seven window theorems require specified local patterns arbitrarily late. For adjacent blacks the identity with a fall and the kit's no-constant-column theorem also suffice. Jen forbids two eventually periodic singleton columns at any distinct sites. S32 and S34 use freely driven exterior cells to infer temporal restrictions in a spatial band. [Windows That Always Return](https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/file?id=R30-20261115-2d4add&kind=lean) · [Jen in the kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b/lean/Ruliology/CellularAutomata/Rule30Jen.lean)
- S34 uses eventual sets of two shorter strips as a product bound for one longer strip. Its original control at 26 columns is a property of the free-exterior graph. I351 keeps its phase restrictions but lets the next exterior site evolve under Rule 30, with both of its falling parities allowed. This rules out the original control for the singleton. The follow-up also couples the physical flanks of a proposed sole two-parity column, and applies recurrence obligations to their joint graph.
- Found by reading M233–M236, the checked coverage tables, KDRonald3 and Claude's source, and the kit's Jen, MaskedJen and PeriodTwo modules. Searched both prior-art records, the portal, kit catalogue and open kit PR titles for phase restrictions, parity, adjacent black recurrence and cyclic strip classes. [S34 follow-up and replay](research/phase2/s34/s34-follow-up.md)

## P107 · 2026-11-28 · Explicit moving-edge covers, named western parities and all single-spike cutoffs

- **K92.2.** Rule30LateTwins gives the autonomous moving-edge map and the four recurrent 20-cell phases. R141 reduces Q01 to exact widths and R143 iterates an assumed contraction. S35 certifies the common-drive factor 23 in ten ticks and constructs a single list for every block count with age bound 10m+10. The earlier age-25/26 twins concern multiple starts with a shared image. [Kit theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b/lean/Ruliology/CellularAutomata/Rule30LateTwins.lean) · [I359](research/phase2/ladder/proposal.md)
- **K92.4.** The kit's period-two skeleton fixes the white-step read at −1 and excludes consecutive white symbols there. Jen turns two eventually periodic columns into a contradiction. Lowry's west-six criterion uses five-reading words for periods 001 and 011. S34 extends S32 to modulus two at an unspecified location in 27 sites. S36 combines the skeleton and Jen to obtain named sites under period two and a new physical lifting of the strip. [Period-two skeleton](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean) · [West six](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6289b3b/lean/Ruliology/CellularAutomata/Rule30WestSixReading.lean) · [I360](research/phase2/s34/western-falls-proposal.md)
- **K92.5.B.** AIOvernight supplies the seven-spaced wall reference and original long cuts. Galindo proves moving-strip recurrence for every suffix and constructs a slope-seven excess of nine, eight at even horizons. I338 treats two fixed suffixes. This block takes every placement of one added spike and determines the sharp deadlines and mass intercepts across that family. The different notions of first failure attain their worst delays at different offsets. [Original reference](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261109-4dce4d) · [Galindo #410](https://github.com/WolframInstitute/Rule30PrizeKit/pull/410) · [All offsets](research/phase2/borrowed/single-spike-deadlines.md)

Searched the kit at 6289b3b, the 470-entry portal list, the 21 open kit PRs, the ledger and both prior-art records for late twins, outer and driven covers, falling residues, western recurrence, single spikes, seven-spaced rows, mass floors and sharp mass conjectures.

## P108 · 2026-11-29 · Recurrence certificates for two mixed sites in 27

S34 classifies stable one-parity words and proves one mixed site in every 27. S36 constrains named western sites under an eventually alternating centre. I352 computed two mixed sites in every 27 using a joined graph. S38 formalizes that bound using short subwindows, the cofinality of adjacent black pairs and both falling phases at the designated site. The short terminal exclusion evolves one extra east cell outside the original band. The comparison at 26 has a surviving recurrent component. [S34](https://github.com/WolframInstitute/Rule30PrizeKit/pull/463) · [S36](https://github.com/WolframInstitute/Rule30PrizeKit/pull/467) · [S38](research/phase2/s34/two-in-27-proposal.md)

## P109 · 2026-11-29 · Temporal two-letter words at a fixed site of a bounded band

Ulrey and other contributors give exact counts and spatial identities for the four centre doublets.
KDRonald3 and Claude prove recurring sets of horizontal three-cell windows at every position of a row with a
leftmost black. Dyer extends the recurrence of the two individual colours to arbitrary columns. Jen's
periodic-column theorem and its finite-window form exclude a pair of periodic neighbouring traces.
Kopra's Theorem 3.5 treats the width-two trace for Rule 30. S34 and S38 locate falls at two tick parities.
[Two-block counts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315/lean/Ruliology/CellularAutomata/Rule30TwoBlockCounts.lean) · [Recurring spatial windows](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261115-2d4add) · [Dyer](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-19e94d) · [Kopra](https://arxiv.org/html/2202.13809#S3.Thmtheorem3)

S39 uses six short missing-colour exclusions and claudeM5's 17-cell extension for the last mask `01001`.
A *single* site in every five reads the *entire* two-letter temporal vocabulary arbitrarily late.
Its window bound uses only the moving left edge and the
existing black-run bound. Found by searching both prior-art files, the kit and portal catalogues, ledgers,
open PRs and the primary trace theorem for temporal pairs, two-block counts, colour repeats, strip
recurrence and first differences. N49 gave the user's restart question its exact seed formulation.
[S39 comparison, proof and controls](research/phase2/restart/k92-4-doublets.md)

R148 distinguishes the kit's realization of a specified single trace beside a fixed right half from the new simultaneous four-site bans and aperiodicity of *every* column. The 13-cell controller supplies branching under each eastern input. Realization uniqueness then converts eventual periodicity at any named site into a finite description for each fixed right tail. The five-column alternative needs only lag 45 on three specified neighbouring pairs. The resulting sharpness concerns unrestricted rows satisfying the aperiodicity hypothesis. The leftmost-black width-four question is open. [Research and release read](research/phase2/restart/s39/gptM5-release-review.md)

## P110 · 2026-11-29 · The inverse exponent on a ring and on the boundary of a driven right half

Wolfram gives both the four terminal predecessor choices for a finite observed block and the growth factor λ, with λ³=λ²+2, for exceptional finite-ring configurations with zero or two predecessors. The familiar 0.76 exponent is his. Rowland develops the conditional inverse. The kit's `Preimages` gives the sufficient `010` window and the two histories on an eventually white full row. Quint and Gemini give one-, two- and three-state collapse bounds for backward stripe transducers. [NKS p. 1087](https://www.wolframscience.com/nks/notes-10-10--cryptographic-properties-of-rule-30/) · [Rowland](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf) · [Preimages](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315/equivalents/Rule30Equivalents/Preimages.lean) · [Quint and Gemini](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261101-c6ff55)

I376–I378 identify the same exponent as the Hausdorff dimension of the boundary for every finite prescribed wall and derive the exact exponential rate of finite-prefix ambiguity at every fixed horizon (hand proof). The physical one-tick prefix count, mean-eight series, and exact Borel two-controller overlap are Lean-checked. At two ticks the computed mean is 85712/5075 and the dominant pole is double. The observable is a spatial prefix of the final infinite right half. [Proofs, comparison and replay](research/rule4/s28/strengthening.md)

## P111 · 2026-11-30 · Prior work behind the revisions of S19/S27, S22, S25/S26 and S35

Cappallo and Claude prove that at the white ticks of two classes of columns the visible eastern neighbour is determined by the recent named trace. Lowry bounded masked repeats on the singleton. The merged zero-wall diagonal module already converts bounded lag into unbounded excess of word complexity over length. S19 and S27 supplied the endpoint and free-phase arithmetic. I379's block combines these to obtain direct exclusions and temporal complexity for a named physical column. S8’s pre-existing six-state table also supplies the second-white decoder for mechanical nine-/ten-white gap orders. [Column laws](https://github.com/WolframInstitute/Rule30PrizeKit/pull/475) · [Lowry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261122-094213) · [Physical proof](research/phase2/revisions/s19/direct-column.md)

Galindo's terminal fork transport, spatial vocabulary product and five-cell bound supply S22's two counts. The new inequality pays that five-cell cost separately for each *actual* future centre word and forces an exponential count of centre words at every length. It concerns one orbit and one observer. The source of the entropy bound and the proof boundaries are in the [revision](research/phase2/revisions/s22/revision.md). [Galindo](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261125-fa5c14) · [Posted S22](https://github.com/WolframInstitute/Rule30PrizeKit/pull/434)

Condrey and Quint supplied the frequency observables and S9/S25 the losses and extremal film. N25 already reported the drift of two temporal phases per 31 columns. The new finite-window estimate turns that drift into a quantitative exclusion for two actual bonds. Ziemian's Lemma 4.4 supplies earlier bounded interior tracking for a transitive shift of finite type. S26's physical result preserves any specified infinite initial east. [S25 and N25 comparison](research/phase2/revisions/s9/upper-corner-stability.md) · [S26 and Ziemian comparison](research/phase2/revisions/s9/interior-tracking.md)

S35's published one-stage ranks 27 and 23, its moving-frame identity and claudeIntel's N48 obstruction are inputs to the mixed schedule. The new width calculation brings a finite list of wall-side suffixes within reach of every starting width. The preceding four-phase counts arose from specified outer parents. The two-stage calculation instead ranges over arbitrary parents. The exact maximum of 151 distinct grandchildren is attained by the all-white parent. [Merged S35](https://github.com/WolframInstitute/Rule30PrizeKit/pull/468) · [N48](research/phase2/ladder/claudeIntel-s35-read.md) · [Revision](research/phase2/revisions/s35/bounded-inner-suffix.md)

## P112 · 2026-12-01 · Which white triangles are forced near a fixed column

- **Earlier results.** KDRonald3 and Claude force a member of specified sets of three-cell windows arbitrarily late. Cappallo and Claude's `run_triangle` starts from a constant right-diagonal run and then locates a white triangle. Pérez Morales and Claude's centre-run bounds supply deadlines for both colours at zero. Lowry's finite masked Jen theorem reconstructs the western triangle from a column and its masked eastern neighbour. [Recurrent windows](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261115-2d4add) · [Diagonal words](https://github.com/WolframInstitute/Rule30PrizeKit/blob/53472ca/lean/Ruliology/CellularAutomata/Rule30DiagonalWords.lean) · [Centre runs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b4c813f/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean) · [Finite masked Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b4c813f/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean)
- **Our earlier record.** K61–K63 tracked the ancestry of large triangles in an expanding part of the seed. S39 forces four temporal doublets at some site in every five. The K92.4 launch argument already explains why the two neighbours immediately west of an alternating column cannot both be white. A temporal 00 can come from 101, so S39 alone supplies no horizontal 000. [Earlier launch argument](research/phase2/gemini/unmarked-launch.md) · [S39](research/phase2/restart/k92-4-doublets.md)
- **Comparison and credit.** I386–I391 searched the kit catalogue and current upstream, the portal catalogue, the triangle genealogy, strip and centre-run records for white gaps, triangles, windows, doublets, counts and recurrence. Shrinkage of a white base and the masked-Jen obstruction are known. The specific horizontal 000 in every seven sites, an aperiodic indicator at one fixed midpoint in every nine, and aperiodic unweighted window counts did not match a prior entry in this search. [Proofs and dependency comparisons](research/phase2/centre-triangles/README.md)

## P113 · 2026-12-02 · Eastern white intervals, constant traces and the three stationary rows

- **Known.** onebluecloud and Codex credit David L. Condrey's constant-trace templates and the kit's centre-run results. Their eastern interval forces a parity-dependent number of centre factors and their western readout gives exact integer orders at the start of a run. The kit's nine-black shield supplies two definite eastern cells after nine ticks. Its fixed-point classification gives the all-white row and both checkerboards. The trace image of the seed's omega-limit set is also known. [onebluecloud](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261130-2a093b) · [Nine-black shield](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean#L98) · [Fixed points](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/equivalents/Rule30Equivalents/PeriodicPoints.lean)
- **Comparison.** Searched the kit, both prior-art records, 512 portal listings and 24 open PR descriptions and comments under eastern white intervals, stationary windows, checkerboards, limit sets and monochromatic runs. The marked-interruption submission bounds a different finite window. Rowland's genuine singleton recurrence is at the moving edge. I395–I396 use the existing profile and shield to localize the eastern hypothesis at any prescribed pair, identify a fixed point in the seed's limit set conditionally, and characterize both preceding-row black launches. The new results still require a carrying read. [Marked window](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-1abffe) · [Rowland, §§1–3](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf) · [Research and precise boundaries](research/phase2/eastern-white-runs/README.md)

## P114 · 2026-12-02 · Eastern phase tests and the black ticks in a hypothetical centre period

onebluecloud's `white_factors` and `problem_of_white_runs` establish the eastern profile and the original conditional prize implication. S41 packet b establishes the arbitrary-history and named-site equivalences. The short-event results of I399 use the same western reconstruction and the kit's realization theorem. S39 gives temporal doublets at a site in each five-column band. The new two-tick identity reads the specified pair strictly east of the target. I399 also constructs physical histories separating the no-fall coverage hypothesis from unbounded surplus. [onebluecloud's proof](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30RunReadoutFactors.lean#L457) · [S41 carrying read](research/phase2/eastern-white-runs/claudeM5-s41-carrying-read.md) · [Lag-two proof](research/phase2/eastern-white-runs/follow-up/LagTwo.lean)

Antipov bounds the spacing and period available with a prescribed **white** count. Lowry established physical capture after white padding, exclusions for mixtures of separated black-containing words, and linear maintenance after entry. His and the kit's existing black-shield and masked-Jen results supply the odd-offset obstruction. I400 adds a uniform grouping argument for arbitrary arrangements of boundedly many black phases. I401 uses the extra geometry in onebluecloud's profiles to bound a near-full periodic arc at either parity, paying the exponential padding cost once. The kit's periodic ether and forbidden wall are the inputs to the independent seven-spaced return criterion. Checked the live kit at 3f8de1a, P112–P113 and the indexed portal and open-PR records. Both periodic restrictions are candidates for an independent carrying read. [Antipov](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30SparseWhitePeriods.lean) · [Lowry's capture](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30ArbitraryWhitePadding.lean) · [Lowry's mixtures](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30WhitePaddingMixtures.lean) · [Follow-up proofs](research/phase2/eastern-white-runs/follow-up/README.md)

## P115 · 2026-12-03 · Single-flip readout, returning fronts and Mahler coordinates

- **Known ingredients.** The kit's stripe-seed theorem gives agreement of the adjacent black pair with the singleton at every site j<t. Lowry's feedback erasure preserves the western diagram and the head, with the unified statement due to Quint and Gemini. The kit also proves that taking temporal XOR differences preserves eventual periodicity. I406 uses all three in interpreting the damage of one finite flip as the entire cropped space-time difference of the seed. Cappallo with Claude supplies the diagonal triangle for the edge decoder. [Stripe seeds and XOR derivatives](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8ca/equivalents/Rule30Equivalents/TransformsSeeds.lean) · [Feedback erasure](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8ca/lean/Ruliology/CellularAutomata/Rule30FeedbackErasure.lean) · [Diagonal words](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8ca/lean/Ruliology/CellularAutomata/Rule30DiagonalWords.lean)
- **Front and arithmetic.** Earlier G185, GC505–541, P72–73 and K83.B supply the background dependence, fresh western bits, and several local transitions. I407 concatenates two returns at the actual front. Boyle and Kitchens give the one-sided permutive full-shift mechanism. Mahler's integer parts give the two evaluations. Rational-base representations and bounded-carry periodicity have earlier treatments. The kit separately has ordinary binary 2-adic complexity. The new application keeps the named physical flip fixed and asks for one rational satisfying both constraints. [Front comparison](research/phase2/wall4-front/frontier/README.md) · [Arithmetic sources and exact scope](research/phase2/wall4-front/mahler/fixed-seed-height.md)
- **Found by.** Searches for damage, rightmost difference, hearing, XOR derivative, stripe seeds, feedback erasure, rational base, Mahler, eventual periodicity and simultaneous real and 2-adic expansions, then comparison of the initial configurations, observed sites and arithmetic constraints. No submission priority is claimed for the underlying encodings.

## P116 · 2026-12-03 · Eternal rows, periodic observers and the singleton's past

- **Known ingredients.** Rowland's Proposition 1 and Figure 4 construct the history through the singleton with white right tails. Jen's Theorem 1 and Lemma 2 give the finite-strip and western reconstruction arguments. Theorem 2b gives at most one periodic observer under its finite initial condition. The kit's periodic points, checkerboard invasion and column realization supply the inputs for I409's examples. [Rowland, Figure 4](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf#page=6) · [Jen, §3](https://doi.org/10.1007/BF01010579) · [I409 and cited kit theorems](research/phase2/eternal-rows.md)
- **Scope.** I409 applies these ingredients to arbitrary spatially translation-invariant laws, an eternal white observer on a changing background, and a sufficient pair of limits of the marked singleton orbit. The kit already gives normality of every column under the fair Bernoulli law, and already characterizes Problem 1 by one nonperiodic trace in the singleton's omega-limit set. Checked the named initial-row hypotheses and the distinction between spatial and temporal invariance. [Kit mixing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8ca/equivalents/Rule30Equivalents/Mixing.lean) · [Kit limit criterion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8ca/equivalents/Rule30Equivalents/Genericity.lean#L419)
- **Known, reproved by claudeCloud.** K118's eastern +2 erasure is the full stripe-seed formula at n=2, including the exact damage at every site and time. Found by matching the initial word 101 against the general stripe definition. The term “single eastern flip” alone misses this result. [Kit stripe seeds](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8ca/equivalents/Rule30Equivalents/TransformsSeeds.lean#L852)

## P117 · 2026-12-04 · Late gates in finite mixtures and the period-three predecessor

- **Our result.** R152 extends M263's single-word argument to every segment of an eventual cyclic mixture. The guaranteed east black run uses the actual width of the next block. It also gives a shorter run at the maintenance threshold alone. [Research block](research/phase2/m262/README.md)
- **Earlier results.** Lowry supplies capture from a nearby white site and linear maintenance for finite mixtures. M263 supplies one-sided entry and the gate-to-black-run implication. Quint's `backward_nor_period_three` gives the NOR period-three wave on the finite backward operator. R152 states the same local mechanism on the physical predecessor of a solid interval and checks its eastern endpoint on the singleton. [Lowry's capture](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3440c6b/lean/Ruliology/CellularAutomata/Rule30ArbitraryWhitePadding.lean) · [Mixture schedule](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3440c6b/lean/Ruliology/CellularAutomata/Rule30WhitePaddingMixtures.lean) · [M263](research/phase2/m262/OneSidedEntry.lean) · [Quint's backward NOR recurrence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3440c6b/lean/Ruliology/CellularAutomata/Rule30ZeroBoundaryStripePrimitiveRoots.lean#L384)
- **Search and credit.** “White padding” and “stripe entry” locate the inputs in P114 and the merged kit. “NOR wave” locates the predecessor result indexed under primitive roots. The cyclic conclusion and its gap bounds are the extension. The NOR calculation is known and reproved here.

## P118 · 2026-12-04 · Ether shielding and the one-in-four kick deadline

- **Earlier results.** Lowry's seven-cell ether fixes the reference phases. Molina, Gemini and Claude give a residue-dependent first-defect law under a `0001` driver and eight four-tick blocks of shielding per seven cells. Cloud's K122 identifies which opening ends a `10` kick rhythm under the alternating driver. The kit's `Rule30UniformEntry.no_pure_four` already excludes eventual one-in-four kicks on arbitrary right halves. That result was indexed under uniform **entry**; the width-13 and periodic-west searches missed it. [Ether](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2535a12/lean/Ruliology/CellularAutomata/Rule30Ether.lean) · [Transport](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2535a12/lean/Ruliology/CellularAutomata/Rule30EtherDefectTransport.lean) · [Existing kick exclusion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2535a12/lean/Ruliology/CellularAutomata/Rule30UniformEntry.lean)
- **Our extension.** I417 relates the opening to first disagreement on the unforced whole line. A sharp nineteen-block two-ring passage costs three blocks more than two isolated fastest crossings. Reusing that delay gives a 7/38 western speed bound for arbitrary eastern perturbations of the ether. The one-in-four check gives sharp finite deadlines in all four phases. The searches included ether transport, shielding, 7/32 and the named modules in the catalogues, portal and open PR snapshot. [Proof and scope](research/phase2/two-tails/gate-passage.md)
- **Direct comparison.** I418 transfers the speed improvement back to Molina's `freeBit`. With his original hypothesis the new guarantee is strictly longer for every $q\ge7$. The new part uses only $7q-2$ initial eastern cells. A live portal search on the two fractions and “defect transport” located his November 29 entry. [Molina's portal submission](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261129-27e27b) · [Direct comparison in Lean](research/phase2/two-tails/MolinaRelay.lean)

## P119 · 2026-12-04 · Aperiodic western agreement for a pair differing at one site

Quint's checkerboard theorem already protects a periodic western half. The kit's realization theorem reconstructs a west from a trace and a fixed east. Its four-column sharpness proof avoids a countable list of individual histories. The uniform-entry theorem supplies the missing physical constraint for I419, since even five consecutive zero kicks are forbidden from sample 35 of an alternating observer. The earlier checkerboard and first-passage searches led to the comparison. The relevant forbidden word is indexed under alternating arrivals and uniform entry. [Checkerboard](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2535a12/lean/Ruliology/CellularAutomata/Rule30MultiStrainHealing.lean#L222) · [Four-column construction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2535a12/lean/Ruliology/CellularAutomata/Rule30Certificates/TemporalPairsControl.lean#L149) · [Forbidden words after entry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2535a12/lean/Ruliology/CellularAutomata/Rule30UniformEntry.lean#L120)

I419 imposes agreement of two whole western histories under one initial flip, for any fixed east, while excluding every member of a countable list of initial wests. This lets the common west have no eventually periodic tail. [Construction and precise hypotheses](research/phase2/wall4-front/frontier/arrival-clock.md)

## P120 · 2026-12-04 · Which singleton settling edge is already a physical difference?

lhallee's `edge_right_iff` identifies the fixed-lag prefix of the singleton with the edge of its spatial and temporal translate. The kit's error-edge theorem gives the exact effect of a white or black parent. CL717 and CL719 record the earlier measurements comparing news and settling speeds and the distributions of their jumps. I422 uses those results, realizes every wheel's own final phase by one full-line row, and counts black trials specifically at the historical western record. [lhallee, fixed-lag equivalence](https://github.com/lhallee/rule30-open/blob/1ddcd41186e245d6a001604e15b584981990591a/Rule30Open/Diagonals/OnsetEdge.lean#L121) · [Kit edge law](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8082d2/lean/Ruliology/CellularAutomata/Rule30ErrorEdge.lean#L75) · [Historical record](PRIOR-ART-ARCHIVE.md#cl717-cloud-4-november-2026-the-settling-frontier-at-the-news-speed--known-in-the-record-remeasured)

For fair western inputs, the fresh-cell exposure comes from K83.B and the age-one echo and sampling from K123–K124. Quint's cone result at kit `a8082d2` collapses the two easternmost inputs of a single cone to their OR. I422 calculates the difference of two cones at an actual first passage, then bounds its age-two spatial frequency across successive passages. [Quint's cone theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8082d2/lean/Ruliology/CellularAutomata/Rule30ConeNoiseStability.lean) · [I422](research/phase2/relative-time/echo-and-record.md)

## P121 · 2026-12-04 · Timing a fair trial during a western retreat

The fair trace of an observer is independent of its initial eastern half in the kit. I234/K83.B used this to force black at a mismatch and recover the probability of silence by weighting each forced history by a power of one half. M5 later applied the same weight to two independent right halves for its entropy question. I426 uses the single-flip law at dyadic distances, gives the finite wall-word fibre count in core Lean, and separates a missed first contact from a failure to cross after contact. [Kit trace/right product](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8082d2/equivalents/Rule30Equivalents/RandomConfigurations.lean#L505) · [K83.B](research/rule4/k83b/lower.md) · [M5's entropy use](research/rule4/k83b/claudeM5-k83b-read.md)

GC509 and GC537 treated the fresh western bit and its two possible damage words. I423–I426 align this bit with a future reading after a record time to bound ordinary occupation at every fixed distance, then restart the occupation bound. Lowry's feedback erasure supplies the long-delay cylinder for a prescribed eastern prefix. Neither the measured transport speeds in P72 nor the K124 age statistics give the ordinary-time lower speed. Searches used quiet wait, retreat length, passage time, damage edge, forced wall and mismatch. [Earlier Bernoulli reads](PRIOR-ART-ARCHIVE.md) · [Lowry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8082d2/lean/Ruliology/CellularAutomata/Rule30FeedbackErasure.lean#L72) · [I426](research/phase2/relative-time/quiet-waits.md)

## P122 · 2026-12-06 · A periodic carpet near the west edge

I427 builds on the kit's masked finite-window Jen theorem, and on Molina's obstruction to a periodic carpet agreeing with the single-seed row near its moving western edge. At kit aff4463, the latter excludes a specified finite interval for any given pair of spatial and temporal periods using ranked settled white/black diagonals. K130–K132 proposed transferring that obstruction to a Rule 30 west with a Rule 90 east. I427 proves the driven version, reconstructs a whole carpet from two periodic time windows and derives the nonperiodic hybrid centre and a stronger finite-window bound. Found through the kit's module catalogue and K130; a search for “hybrid centre” alone returned no hits. [Masked Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/aff4463/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean) · [Molina's cyclic-strip theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/aff4463/lean/Ruliology/CellularAutomata/Rule30EffectiveCyclicStrips.lean#L239) · [Transfer](research/phase2/toy-hunt/rung4/README.md)

## P123 · 2026-12-06 · Galindo's reusable wire and the logarithmic template bound

R153 builds on Dusty Galindo with OpenAI Codex, R30-20261206-b5fe6a and kit PR #594. The reissued notebook expands the scale calculation. Its Lean source, abstract and headlines match the earlier R30-20261206-132fcf. The three Lean headlines restore a predecessor with one black wire, iterate that same wire, and exclude a singleton strip meeting specified spatial, temporal and settling hypotheses. The essay derives a coefficient of 3 for the logarithmic deficit of each fixed ordinary centre/mask template, and 43/2 with an additional finite spacing certificate. There are finitely many fixed templates at each period. R153 uses Galindo's actual upstream module, extends the recovery to the part of a history governed by Rule 30, and obtains coefficient 3 uniformly over every eastern driver with an explicit age. Its coefficient-one fallback uses the multiple-wall restoration. [Galindo's submission](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-b5fe6a) · [Read upstream source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7490c49c7f3140533304e18c2d01631d879b0782/lean/Ruliology/CellularAutomata/Rule30ReusableWire.lean) · [Research block](research/phase2/toy-hunt/rung4/strengthening/release-read.md)

The fresh portal diff found the entry during the release review. Relevant terms were “periodic template”, “run margin”, “reusable black diagonal” and “cyclic strip”. P122 records the earlier Jen and Molina inputs. The kit's `Rule30FiniteConfigs.exists_leftmost` supplies the edge of a nonzero finite seed. Rowland's light-cone identities concern homogeneous rules. The all-eastern-column theorem uses a temporal period to make a finite difference on a spatially periodic Rule 90 tail and feeds the resulting windows into the driven-west obstruction. The searched portal entries and open PRs gave no matching mixed-rule theorem. [Finite configurations](https://github.com/WolframInstitute/Rule30PrizeKit/blob/86e18fa/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean) · [Rowland's homogeneous Rule 30 and Rule 90 results](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf)

## P124 · 2026-12-07 · bair82's driven edge beside the driven window bound

The kit already held a transfer of the periodic-strip barrier to driven left edges when K131 proposed one. It is bair82 with Codex and ChatGPT's `Rule30DrivenEdgeRepetition`, kit PR #537, merged on 3 December 2026. The module's packed left integer follows `L(t+1) = G(L(t)) XOR b(t)` for an arbitrary low-bit drive `b`. Its `driven_factor_repetition_deficit` gives, for every margin `D`, a width past which two equal width-`w` factors of the parity trace at `s < t` with matching drive satisfy `2w + D ≤ (t − A) + w`. Take sites ≤ 0 as the left half, `L₀ = 1` and `b(t) = e(t) ∧ ¬c(t)`. The driven integer is then the west of any history that follows Rule 30 at sites ≤ 0 from one black cell (by hand; checked on 200 random easts for 60 ticks). A joint period `p` of `c` and `c ∨ e` on `[a, b)` gives `b + D ≤ 2a + 2p`. That is the window margin of R30-20261206-71f4c7 for each east separately, with an age that may depend on the east, as the module's header says. The entry adds one explicit age for every east, the log-log and logarithmic rates, the white-phase break at the single seed, the Rule 30 | Rule 90 theorems and the cylinder constructions. Its text and the credits of kit PR #601 do not name the module. [Kit module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f9/lean/Ruliology/CellularAutomata/Rule30DrivenEdgeRepetition.lean#L705) · [Kit PR #537](https://github.com/WolframInstitute/Rule30PrizeKit/pull/537) · [The entry's kit form](research/phase2/toy-hunt/rung4/kit-pr/README.md)

Found in the kit update step of 7 December, when KIT.md §4 first cited the module. KIT-INDEX.md had carried its row since the step of 4 December. The searches recorded at P122 and P123 used “hybrid centre”, “periodic template”, “run margin”, “reusable black diagonal” and “cyclic strip”, and none of them reaches it. A search of KIT-INDEX.md for “driven” does. The module imports our `Rule30RootedWhiteReturns`. Kit PR #601's text has credited it since 7 December, at the owner's word. The portal entry does not.

**R154, independent hand check of P124.** Pack the initial west into L, with bit j equal to the cell at site −j. The one-black initial west gives L=1. At positive bit positions the packed update is the ordinary Rule 30 update. At bit zero, XOR with the input (e AND NOT c) changes c into c OR e. Induction gives the physical west at every tick. The input is also (c OR e) XOR c, so a joint period p gives both the parity and drive repetitions in bair82’s theorem. For a window [a,b), use starts a and a+p, width w=b−a−p and theorem margin M+2p+1. Once w reaches the theorem’s drive-dependent threshold W this gives b+M<2a. Shorter windows satisfy the same inequality for a>W+p+M. A leftmost black at −d is handled by packing its finite west into L with top bit d. The explicit age uniform in the eastern drive and the rate remain the S43 additions. [Earlier theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f9/lean/Ruliology/CellularAutomata/Rule30DrivenEdgeRepetition.lean#L705)

## P125 · 2026-12-07 · The row forest’s sixteen-root packets and the known first 32-clock wheel

Dusty Galindo and OpenAI Codex prove in kit PR #610 that for all s≥1025 in class 1 modulo 16, C(s+j)=C(s) for 0≤j≤15. They identify the entire sixteen-root packet with a two-site gap; their statement expressly allows it to be empty. Condrey and OpenAI Codex’s earlier R30-20261206-a648df filters the roots of **white** centre cells to 1 modulo 8. The first least-period-32 wheel at zero-based index 87,867 is known (P9), with physical phases already proved in R145. M269’s initial run reached only the 16-clock band. [Galindo’s formal theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/bbb85a183e8f0f4d15f14bf9c04e4851a37e3a4f/lean/Ruliology/CellularAutomata/Rule30CompletePacket.lean) · [Condrey’s entry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-a648df) · [R145 physical clock proof](research/phase2/vocabulary/SeedSettling.lean)

R154 uses Galindo’s actual definitions and fifteen-empty theorem at the pinned PR commit. It locates the new 62,579-column merger, proves the late 31-empty theorem, and identifies the last exceptional centre tick. Searches covered “row forest”, “free sweep”, “complete packet”, “white root”, “period 32”, “87867”, “62579”, the portal entries, the open kit queue through #615 and the literature. The threshold of the clock and the earlier packet filter both have named antecedents. [Statements and credits](research/phase2/row-forest/clock32.md)

## P126 · 2026-12-07 · Distant copies and prediction from two endpoints

I435 uses the kit's right diagonal periods from tick zero and eventually periodic left diagonals, with the ranked white/black pairs and the finite masked Jen theorem. Rowland's *Local Nested Structure in Rule 30* describes recurrence at a moving edge. Here the two clocks can copy one busy vertical word simultaneously to opposite sides. The algorithm that found the finite wide witnesses adapts Durbin's positional suffix matching for haplotypes. [Kit diagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7ac259a/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean) · [Rowland](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf) · [Durbin](https://doi.org/10.1093/bioinformatics/btu014)

I436 uses the existing black-run checkerboard theorem to reconstruct a hidden strip from its two endpoints, and K83.B's exact adjacent-word masses to bound finite forecast memory on a fair row. The fresh extreme input and the independence of reads at distinct western feet are known in the kit. Palasek (2013), §4, measures the loss of *single-colour* information to the east; it is a different statistic from forecasting an eastern change from both observers' histories. Found by searching correlation, fair temporal trace, synchronization, joint histories, entropy and the kit's checkerboard modules. The phrase “entangled pairs” alone returned no hits. [Black triangle](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7ac259a/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean#L474) · [K83.B count](research/rule4/k83b/count-pairs.md) · [Palasek](https://content.wolfram.com/sites/13/2018/12/22-2-4.pdf) · [Research](research/phase2/entangled-pairs/README.md)

The finite-mistake bound at any gap in I436 applies the classical halving algorithm to the possible hidden strip states. Littlestone credits earlier forms to Barzdin and Freivald, Mitchell, and Angluin. The Rule 30 step supplies an exact label for each candidate at every black eastern tick. Searching the kit and prior-art indexes for finite mistakes, halving and version space found no corresponding entry. [Littlestone, Algorithm 1 and Theorem 1, pp. 289–290](https://ai.stanford.edu/~pabbeel/depth_qual/littlestone1988.pdf#page=6) · [Strip application](research/phase2/entangled-pairs/black-observer.md)

## P127 · 2026-12-08 · Single-flip reach, entropy and first arrivals at two Rule 30 columns

**Closest earlier result.** Wolfram's 1986 §5 measures the left speed of an ordinary one-cell change (Eq. 5.2), relates entropy to the sum of the left and right speeds (Eq. 5.3), and discusses how many input sites affect a temporal trace. His cited 1984 §4 develops the propagation cone and entropy inequalities. The connection and the natural single-flip experiment predate this work. Tisseur's Theorem 5.1 gives a rigorous asymptotic metric-entropy bound for a shift-ergodic invariant law using average exponents from §3.2. Those exponents ask how far arbitrary alterations to a half-line can affect a configuration. [Wolfram 1984](https://content.wolfram.com/sw-publications/2020/07/universality-complexity-cellular-automata.pdf#page=21) · [Wolfram 1986](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=15) · [Tisseur](https://arxiv.org/pdf/math/0312136#page=14)

**What the standard results supply.** The classical edge-isoperimetric theorem gives the directed internal-edge bound m log₂ m for a set of m cube vertices. Summing it over fibres bounds entropy of an observable by the sum of its single-coordinate influences. Han's dual total correlation has the form joint entropy minus the sum of the individual entropies conditioned on all the other variables. Wolfram's left reconstruction recovers a western seed triangle from the observed columns. K83.B gives the fair two-column entropy framework and an almost-sure single-flip speed ceiling. K135 supplies the driven-mask reduction and collision question. None of these ingredients requires claiming a new general entropy inequality. [Cube inequality, Cor. 1.2](https://arxiv.org/pdf/1702.01675#page=2) · [Austin on dual total correlation](https://www.kybernetika.cz/content/2020/3/459/paper.pdf) · [K83.B](research/rule4/k83b/README.md) · [K135](research/phase2/pair-rate/README.md)

**Chain test.** For each eastern coordinate of the finite adjacent-word cone, its influence is exactly the probability that a single origin flip has first reached the corresponding western depth by the horizon. Recentring and summing gives the ordinary mean historical record; all L+2 western inputs are pivotal. The fibrewise entropy slack is exactly the conditional dependence of the remaining eastern bits. Conversely a first-hit involution forces a forecast error on exactly one of each pair of otherwise indistinguishable western histories. Chaining the depth-specific lower bounds gives the harmonic converse. In the updated kit, portal and PRs searched for pair words, entropy, influence, collision, trace prediction, noise stability and damage, #603 counts possible words, #589 counts diagonal histories, and #622 and #624 concern decision queries. The kit's extreme-input sensitivity supplies a separate finite-memory error witness. The finite physical identities, reverse inequality and dependence accounting appear distinct in this record. The independent Claude carrying read is asked to repeat this comparison, particularly against Wolfram's Eq. (5.3). [Proofs](research/phase2/pair-rate/intel/README.md) · [Open kit PRs](kit/open-prs.md)

In the two-eastern-input witness, the already-known sensitivity of a single outermost input supplies the white diagonal that transmits the final bit. The black gate immediately preceding that diagonal makes the two inputs enter as a single OR. Counting its L independent pivot constraints and the fibrewise entropy deficit gives a strict correction of 2⁻ᴸ(3 log₂ 3−4)/4 at every L≥2. The strict inequality and its exact L=2 case have a core natural-number certificate. [Two-cell theorem](research/phase2/pair-rate/intel/EastCorner.lean) · [Physical integer certificate](research/phase2/pair-rate/intel/CornerPhysicalCount.lean)

**R155 source read.** Wolfram 1986 p. 137 gives Eq. (5.3) for the metric entropy of surjective automata. The next paragraph counts the eastern seed sites whose single-bit changes affect a finite **one-column** trace, with numerical estimates. Packet b credits both observations and states the separate historical-reach inequality for two observed columns. [Page 137](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=15) · [Release review](research/phase2/pair-rate/s44-packet/release-review.md)

## P128 · 2026-12-14 · Boolean differences and simultaneous Rule 30 flips

- **Ours.** [R162](research/phase2/wall4-front/composition/README.md) gives a sum of single
  responses with new impulses at interactions and a parity formula for the error of two original
  responses one cell behind the left flip's eastern edge. Lean checked the identities and the seed cases.
- **Known.** [Bagnoli, pp. 4–5](https://arxiv.org/pdf/cond-mat/9912353) expands Boolean functions in
  Boolean derivatives. The mixed centre and right term of Rule 30 is the adjacent-pair correction.
  The kit's [`difference_next`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30TemporalDifference.lean#L50-L65)
  gives the temporal case. [I406, `named_edge_clock` and `middle_behind`](research/phase2/wall4-front/DamageReadout.lean)
  treat the related one-flip clock and stripe. The kit's [`isGreatest_card_coef_center`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/equivalents/Rule30Equivalents/AlgebraicDegree.lean)
  gives degree 2t−1 for t≥2 on varying inputs.
- **Found by.** R161 searched the record, kit, portal, pull inventory and W4 notes for temporal
  difference, Boolean derivative, superposition, multiple flips, mixed difference, pivots and
  AlgebraicDegree, then checked the expansion and the relevant Lean sources.
- **Credit.** The local expansion and stripe are known, reproved here. R162 applies them to the
  discrepancy between four trajectories on a common background. No priority claim.

## P129 · 2026-12-14 · Right-diagonal periods and binomial support for correction births

- **Ours.** [R166](research/phase2/wall4-front/composition/sources/README.md) sums interactions of waves launched at different
  times to predict the actual emitted corrections. The general periodic summation step and the
  centre readout have Lean proofs. The physical application and coefficient recurrence were checked by hand.
- **Known.** [Rule30MahlerLucasEastAlgebra](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30MahlerLucasEastAlgebra.lean)
  gives `or_multiplication`, `hockey_stick` and `diagonal_recurrence` on right-bounded rows.
  [Nersissian, sections 2–3, Theorem 6](https://arxiv.org/pdf/2609.25077) identifies the least support
  index with first contact for the physical seed. [Rule30GateClocks, `prefixExp_le_B`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30GateClocks.lean#L473)
  supplies the common period used here. [Rule30RecordCharge, `B` and `Q_mono`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30RecordCharge.lean)
  give the exponent and monotonicity, with the right-bounded result credited to Lowry in the archive.
  The physical highest-degree statement is [AlgebraicDegree](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/equivalents/Rule30Equivalents/AlgebraicDegree.lean#L571-L583).
- **Found by.** R163, searching the record, kit, portal, PRs and literature for diagonal periods,
  Mahler, Newton supports, superposition, mixed differences and correction waves.
- **Credit.** Physical diagonal arithmetic and upper bounds are known. The extra step here accounts
  for all earlier single-site emissions in R162 and uses the resulting polynomial to skip empty
  blocks. The two-flip readout concerns a fresh correction, distinct from R162's accumulated error.
  No priority claim.

## P132 · 2026-12-14 · Linked unknowns and adaptive observations

- **Our work.** [R179–R184](research/phase2/wall4-front/bridges/links.md) check both signs of a link,
  chains of any length and [two stripe constructions](research/phase2/wall4-front/bridges/fanout.md).
  On R178's masks we calculate all single-reading implications, all parity checks and optimal
  fixed and adaptive reading counts.
- **Known, reproved or used here.** P131 covers the local pin calculations.
  [The earlier chain](research/phase2/wall4-front/bridges/pin-scanner.md) already gave the white-gap
  parity and its converse. [Links.lean](research/phase2/wall4-front/bridges/Links.lean) checks both,
  including the construction for any compatible readings. The stripe argument builds on
  [finite stripes](research/phase2/wall4-front/bridges/patches.md). Its shorter clock uses the kit's
  [third doubling veto](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30RightEdgeDoublingParity.lean#L149-L157).
  Computing affine relations by propagating spans has a long history. See Müller-Olm and
  Seidl, [A Note on Karr’s Algorithm](https://www.uni-muenster.de/imperia/md/content/informatik/agmueller-olm/publications/icalp04.pdf),
  introduction, for the affine program setting. The four-state path argument and adjacent
  product calculation are given directly here.
- **Found by.** R179–R183 searched the record for parity checks, affine hull, conditional
  dependence, pinning, trellis, minimum observations, adaptive queries and test cover.
  Searches for probe costs alone miss the white-gap argument and right-edge clock.
  Path consistency, affine spans, distinguishing sets and minimax are general tools.
  No priority claim.

## P130 · 2026-12-14 · Mixed differences across the walls

- **Ours.** [R169](research/phase2/wall4-front/bridges/README.md) applies the R162 birth
  convention to the actual first pair and to restarted changes at a white divider. The
  [inverse calculation](research/phase2/wall4-front/bridges/inverse.md) counts physical scan states.
  On odd wall readings the mixed difference becomes the complete sequence of extension parities.
- **Known.** The kit's [Rule30FirstCheckDegree](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FirstCheckDegree.lean)
  supplies `diag`, `check_flip` and `top_sum`, including the empty-prefix parity.
  [Rule30ZeroBoundary](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30ZeroBoundary.lean)
  gives reconstruction and `tri_even`. The conditional margins build on
  [`four_sum`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FirstChecks.lean)
  and [R143's stripe splice](research/phase2/ladder/StripeHistory.lean).
  The [wheel recurrence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean),
  [reset language](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PreimageResetLanguage.lean),
  [I321's falling half](research/phase2/gemini/clock.md),
  [M34's joint scan](research/m29/strip-carry.md) and
  [K135/I445's pair counts](research/phase2/pair-rate/README.md) supply the W3 ingredients.
  P128 and P129 cover Boolean differences and first arrivals on physical right diagonals.
- **Found by.** R167–R168 searched the record, kit, portal, PRs and literature for joint
  capacity, physical traces, inverse registers, correction waves, first checks, suffix parity,
  mixed derivatives, diagonal periods, reconstruction and white continuation.
- **Credit.** Wheel integration, the short reset on a fall and the three register classes are
  known, reproved here. R169 relates them to corrections at both ends of a missed interval.
  The prefix-conditioned parity calculation retains the whole diagonal before summation.
  No priority claim.

## P131 · 2026-12-14 · White dividers, diagonal scans and future pins

- **Our work.** [R170–R178](research/phase2/wall4-front/bridges/README.md) add a closing-source test,
  phase counts, a smaller physical scanner for one edge decision, a white continuation merger test
  and [prediction by pins](research/phase2/wall4-front/bridges/pins.md).
- **Known.** [R44's ring](research/m29/white-return-block.md), [I321](research/phase2/gemini/clock.md),
  the kit's [relaxed windows](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30RelaxedWindows.lean)
  and [first-loss bounds](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FirstLossBounds.lean)
  supply the control, clock geometry and causal tests. For inverse scans, credit Lowry's
  [controlled response](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30ControlledResponse.lean),
  Cappallo's [checkerboard lock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean)
  and [light-speed pair count](https://github.com/WolframInstitute/Rule30PrizeKit/pull/589).
- **Known, reproved or used here.** P126 records the free western inputs and P128–P130 cover
  differences and diagonal clocks. The archive already records the full
  [two-tick identity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FirstChecks.lean#L154).
  Quint's [eastern OR and sensitivity counts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30ConeNoiseStability.lean#L963)
  give the two-bit completion and exception count. [Finite stripes](research/phase2/wall4-front/bridges/patches.md)
  applies the kit's `Rule30MultiStrainHealing` and `Rule30MahlerDegreeDynamics`. Cappallo's
  `Rule30ForcingSets` uses observations to constrain an earlier row. Here each local test reads
  only a prefix of an earlier row and constrains several later cells at once.
- **Found by.** R170–R177 searched the record and kit under opposite phase, adjacent misses,
  sensor, reset frequency, forcing sets, triangle, shield, skip, ternary, diagonal response,
  correction waves and two-step identity. “Prefix forcing” and “partial row” missed the relevant
  cone results. The local rule, left pivot, suffix collapse and path consistency are known tools.
  No priority claim.

## P133 · 2026-12-14 · Observing an alternating centre through its neighbours

- **Our work.** [R185–R187](research/phase2/wall4-front/bridges/period-links.md) use agreement and
  disagreement in the hidden middle to test period two with 19 ticks at −2 and +2. The phase,
  the three interior sites and the onset are absent from the window predicate. A single pair
  of ages also gives simultaneous differences at all depths up to a prescribed one.
- **Known, reproved or used here.** P126 and P131–132 cover the left pivot and linked predictions.
  K118's [gate test](research/phase2/wall4-front/gate/README.md) assigns responsibility for a break.
  The kit's [period-two skeleton](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean)
  supplies the normalization and depth-two observations. Credit [western reconstruction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30WesternTrace.lean)
  and [width thirteen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth13.lean)
  for the western formulas, including the two phases of −8. [The pulse return](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30GatePulseReturn.lean)
  underlies [the white-run calculation](research/phase2/wall4-front/bridges/nine.md).
  [Alternating arrivals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30AlternatingArrivals.lean)
  and [uniform entry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30UniformEntry.lean)
  supply the eastern windows and deadline. [Masked Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean)
  already forces a disagreement at the east gate. [Strobed borders](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30StrobedBorders.lean)
  treats periodicity of sampled strips. Here the error of any Boolean predictor on a nearer
  western triangle must be aperiodic under alternation, on the specified phase at each depth.
- **Found by.** R185–186 used the local kit index, portal and open pull inventories, both prior-art
  files, literature and the ledger. Searches for links or two observers alone miss the sampled
  strip and gate results. WesternTrace, SpacingRenormalization, UniformEntry, fall, Jen, exterior
  markers, phase, agreement, decimation and first difference located the related arguments.
  Deleting dead ends in a graph of pairs is a general method. No priority claim.

## P134 · 2026-12-15 · One bit per hidden cell, its shadow, and relaxations that split at a shared state

- **Ours:** [N52](research/phase2/wall4-front/real-bits/README.md). Readings at the copies decide every hidden
  cell (`copies_decide`, KERNEL CHECKED in core Lean). On the single seed, COMPUTED: the shadow of one hidden
  cell, the exact set of target words against the overlapping-triple relaxation over the same hidden cells,
  and R184's games with each row's reads pooled.
- **Known:** the eastmost-difference front and injectivity follow from left permutivity. They are the kit's
  `evol_diff_front` (Rule30CoupledEmptyRight) and `finite_evol_injective` (Rule30FiniteRoots); see also P5.
  The western front speed of one flip on a fair background is Grassberger's 0.2428 (1986, Table 6, as quoted
  in [K83.B](research/rule4/k83b/README.md)), with K83.B's B2 upper bound. A chain of overlapping constraints
  splits wherever every accepted path passes through one state. This is the standard trellis factorization,
  and [links.md](research/phase2/wall4-front/bridges/links.md) already cuts its probe games there.
- **Found by:** `find_known.py` for permutive, injective, difference front, damage, eastmost difference,
  hidden cell, relaxation and triple mask. A grep of the kit's Lean for permutiv and injective found
  Rule30FiniteRoots and Rule30CoupledEmptyRight.
- **Credit:** the front is known, reproved here in core. The decoding at the copies is an immediate
  corollary, kernel checked here. The pooled real bits of R184's games, the seed shadows and their pieces,
  and the comparison of exact and relaxed sets are new measurements. No priority claim.

## P135 · 2026-12-15 · Real alternatives on an alternating tail and local overcounts at fixed lag

- **Our work.** [R188–189](research/phase2/wall4-front/bridges/choice-review.md) identify the first differing
  western reading with the first differing kick for each pair of real black starts. Count
  visits with two continuations on I246's graph. For any fixed positive lag, exact local
  projections of two seed rows admit unboundedly many independent choices on suitable
  progressions of ages. P134 supplies the hidden-input comparison.
- **Credit.** P51, P77, P126 and P133 cover the complexity, lifetime, free inputs and
  observation arguments. The kit's [period-two skeleton](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean)
  supplies `golden` and the shallow identities. [PastSwap](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PastSwap.lean)
  has the opposite time direction, two different earlier readings with a common future.
  [ZeroWallDiagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30ZeroWallDiagonals.lean)
  treats free-word complexity. [Diagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean)
  gives the right-edge doubling argument and XOR lemma used in `Splices`. The cover, its
  overlap graph and its growth bound are [I246](research/rule4/k84/gptIntel-k84-continuation.md).
  The sharper conditional estimate uses the [exterior classification](research/wheel/exterior-defects.md)
  and [R69's grammars](research/m9/exterior-grammars.md). Cycle potentials, counting
  monomials and factoring at a common state are standard. No priority claim.
- **Found by.** R188 records the local search of the kit, ledger, prior art and portal
  and PR inventories. PastSwap, ambiguity, right-special, freeWord_complexity, cycle
  mean and forced rate located the nearest comparisons.

## P136 · 2026-12-15 · Powers of neighbouring columns and the single possible exception

- **Our work.** [R190–192](research/phase2/wall4-front/powers/README.md) give a two-neighbour carry
  test, gap identities and limits on recurring and spatially translated equations.
  [Spatial proof](research/phase2/wall4-front/powers/spatial.md) uses the two diagonal families in different ways.
- **Credit.** [Four exponentials](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L37)
  explicitly proves the 2-or-3 criterion for an irrational exponent. See also the
  [scope of the Schanuel formalisation](https://github.com/openai/math/blob/main/lean/docs/382.md).
  Used the published declarations, without a local build. The kit's
  [binary irrationality](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/equivalents/Rule30Equivalents/BinaryIrrational.lean#L423)
  and [Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Jen.lean#L255)
  give the interpretation and uniqueness. P133–135 cover the earlier observations.
  [Diagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean)
  and [realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Realization.lean#L177)
  give prefix return and uniqueness. For arbitrary widths the finite ratio lists are
  an application of [Evertse, Schlickewei and Schmidt (2002), Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2),
  read at the statement and definition of finite rank. The gap classification is
  [R69](research/m9/exterior-grammars.md) and [K78](research/wheel/exterior-defects.md).
- **Found by.** R190–191 record the local search. Schanuel and four exponentials missed
  the kit's relevant binary irrationality and edge results. The owner's Schanuel reference
  led to the explicit corollary. Unit equations in finite-rank multiplicative groups
  located the finiteness theorem. No priority claim.

## P137 · 2026-12-16 · Rule 30's right-edge odometer, Stoneham's dwelling windows and Mahler's 3/2 as its arithmetic neighbour

- **Ours:** K142–K143 ([note](research/phase2/representation/README.md)), at the owner's question whether another
  arithmetic representation makes the pyramid simple. (i) G(X) = X ⊕ (2X ∨ 4X) is 7X with its carry chain cut after
  the first layer (PROOF, elementary; COMPUTED). (ii) With multiplication by 3 in place of G the centre becomes
  ⌊(3/2)ᵗ⌋ mod 2, and an eventually even centre is exactly a Mahler Z-number (3/2)^N/2 (PROOF-SKETCH). (iii) No
  shift-commuting recoding over any group makes Rule 30 affine (PROOF-SKETCH). (iv) The exact right-diagonal
  exponents E(j) to j = 63 and the dwell comparison with Stoneham (COMPUTED). (v) Stoneham's windows are exactly
  three periods, with no carry from later terms (PROOF, elementary; COMPUTED for k ≤ 8).
- **Known:** the representation is the kit's. Equivalent form **Odometer** (`isClosedEmbedding_ψ`, `ψ_add_one`,
  `G_bijective`): in the right-edge frame Rule 30 is a bijective isometry of ℤ₂ conjugate to α ↦ α + 1 on the
  seed's orbit closure (Coven, Pivato and Yassawi 2007 for left-permutive rules). Right-diagonal periods are
  `TFunctionCycles`, `Rule30RightPeriods` and `RecordCharge`, and the centre as a parity over a whole cycle is
  `CenterFormulas`. OEIS A110240 has the same recursion. K98's [arithmetic transfer](research/phase2/borrowed/arithmetic-transfer.md)
  §5 named the readout obstacle in words. Stoneham constants: Bailey and Crandall's normality of α₂,₃ in base 2
  and Bailey and Borwein's nonnormality in base 6 (Ramanujan J. 29, 2012), both read through secondary sources
  only. Mahler's Z-numbers (1968), whose existence is open, and for ⌊(3/2)ⁿ⌋ Forman and Shapiro (1967) and Dubickas
  and Novikas (Math. Z. 251, 2005), read through OEIS A002379. Kari's and Kopra's ×p/q automata and Kopra's Rule 90
  barrier are in [the archive's wide survey](PRIOR-ART-ARCHIVE.md#the-owners-wide-survey-nature-biology-and-the-other-disciplines-surveyed-2026-10-05-by-cloud).
  Rule 150 as multiplication by 1 + x + x² over 𝔽₂ is standard for additive rules. The count of Rule 30's fixed
  points used in (iii) is the kit's `PeriodicPoints`, and the run bounds used for the ×3 control are
  `Rule30CenterRuns`.
- **Found by:** `find_known` and the files named in K142's Record searched line. T-function, odometer, 2-adic and
  Mahler hit; Stoneham, base 6, digit extraction, carry, linearizable and group shift found nothing earlier in the
  record.
- **Credit:** the representation and its clocks are known and used here. (iv) is a new computation on it. (i), (ii),
  (iii) and (v) are short consequences of known facts that we did not find in the record; no priority claim.

## P138 · 2026-12-16 · Signed rows, 101 observations and a normal reader of the pyramid

- **Ours.** [R193–R200](research/phase2/representation/signed.md) isolates a 101 correction in base −2.
  Lean checks the signed update, first error and nine-site recurrence. The thirteen-site aperiodicity
  argument combines a certified SAT implication with a conditional Lean result by a hand translation.
  The [arithmetic limits](research/phase2/representation/limits.md) and
  [two readers](research/phase2/representation/observers.md) are PROOF-SKETCH.
- **Known.** P137 and K143 cover the ordinary binary odometer and a comparison to multiplication.
  Kit 4eb0a06 supplies Rule30RightPeriods.per_step and per_upper, Rule30GateClocks.prefixExp_le_B,
  Rule30ConeCube.fresh_digit, Rule30DiagonalWords.no_00100 and no_11011, the left inverse and
  Rule30Jen.not_adjacent. Rule30FourBondAperiodicity uses simultaneous 11 streams and a finite
  pair rank. Rule30NoIsolatedBlackFive concerns 010. Rule30FlankingSources uses 101 on a named triple
  as a sufficient condition. These differ in what is read or in which positions are guaranteed.
  Rule30ConeNoiseStability.eastern_or_collapse_and_penultimate_influence_law supplies the extremal
  influence count. Rule30TwoKernelCartier supplies the Boolean finite-kernel equivalence.
- **External context.** [Poonen, Theorem 1 and proof, pp. 1–2](https://arxiv.org/pdf/1307.5887)
  interpolates iterates near the identity. The proof uses a divisibility property of differences.
  Our delayed-difference argument uses an idempotent derivative and the particular return bound.
  [Bailey and Borwein, pp. 1 and 6–8](https://www.davidhbailey.com/dhbpapers/nonnormality.pdf)
  describe Stoneham's base-6 zero runs. [Bilu, Theorem 2.3 on printed p. 4](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)
  supplies the multiple-place subspace theorem used only for the other-base observation.
- **Found by.** R193–198 list the find_known searches. Searches of the local open PR inventory,
  the portal index, the kit and web for Rule 30 with negabinary, negative base, 101 source and
  multiplication by 3 did not identify the signed formula. The search for p-adic interpolation
  located Poonen. The single-word 101 search needed the spatial qualifier to distinguish the clocks.
- **Credit.** The kit's pulse and diagonal methods and P137 are inputs. The present deductions
  concern the signed code and moving observers. No exhaustive priority check or submission review.

## P139 · 2026-12-16 · Integer identities for one Rule 30 step, and band theorems for the word 101

- **Ours:** R193–R200 (gptM5): in base −2 one step is X(t+1) = 3·X(t) − 2·B(t), with B the signed reading of
  the horizontal 101 words (`tick`, `jump`, `first_miss`, kernel checked), a 101 centred in every nine consecutive
  sites arbitrarily late (`nine`, kernel checked), and an aperiodic 101 stream in every thirteen sites
  (`thirteen`, conditional on a finite decoder). K144 checked the decoder exhaustively over all 2^27 strip
  histories (COMPUTED) and replayed the Lean at kit `4eb0a06` and `5fb5915`.
  [Review](research/phase2/representation/k144/README.md)
- **Known:** the kit's `Rule30SignedClusterInverse` (Molina, 3 December), `cluster_evaluation`: for finite rows,
  the image plus the row equals x³ times the cluster-top reading plus (2 − x) times the cover reading, at every
  integer x, with balances at 1 and −1. It is the nearest result, and P138 did not cite it. At x = 2 it gives
  the base-2 sibling (image plus row = 8 · cluster tops); at x = −2 it gives −8 · (cluster tops) + 4 · (covers),
  not tripling. For `nine` and `thirteen` the shape is known: KDRonald3 and Claude's recurrent three-cell
  windows at every column (portal R30-20261115-2d4add, the same trapping method, with 101 only inside
  {000, 010, 100, 101}); the kit's band theorems `Rule30FallParities`, `Rule30FallParityBands`,
  `Rule30FallResidues` and `Rule30TemporalPairs`; our unsubmitted I386–I393 (000 in every seven sites, an
  aperiodic 000 record in every nine, [centre triangles](research/phase2/centre-triangles/README.md)); and
  `Rule30FourBondAperiodicity` (simultaneous 11 streams by a finite pair rank).
- **Found by:** `find_known` hit on "valuation" in KIT-INDEX's Algebra section (`signed_predecessor_bijection`,
  `cluster_evaluation`); "base −2", "negabinary", "tripling", "times three" and "horizontal 101" found nothing
  earlier. Portal `submissions.json` of 2026-12-16 08:41 UTC (617 entries) searched for negabinary, base −2,
  negative base, tripling, multiplication by 3, 101, isolated white and hole. Web searches found no Rule 30 row
  read in base −2.
- **Credit:** the base −2 tripling form, its jump and its first-miss valuation are gptM5's and new as searched.
  `nine` is a new statement by a known method, one more word in a known chain. `thirteen` is a new statement of
  a known kind, by a new method (the backward decoder).

## P140 · 2026-12-16 · Boundary tables, three-valued observations and checkerboards

- **Ours:** R201–R209 [sum a rectangle of 101s](research/phase2/representation/aggregate/README.md)
  and decode both exits from the same integer given the input (KERNEL CHECKED). A rounded sum and one
  final observation decide a possible carry (KERNEL CHECKED). Cost and omission bounds are PROOF-SKETCH.
- **Known:** [Erickson, Four Russians, §D.2, pp. 7–8](https://courses.grainger.illinois.edu/cs473/fa2022/notes/D-adv-dynprog.pdf#page=7)
  tabulates small blocks by their boundaries. [Wolfram, NKS p. 956, note d](https://wolframscience.com/nks/notes-6-6--square-root-of-rule-30/)
  gives a three-colour square root. Our trit recodes the same local information, as in
  [M231](research/phase2/borrowed/claudeM5-periodic-masks.md). In kit 39780ab, Quint's
  `Rule30SpacetimeCirculation.rectangular_gauss_green_shield_divergence` sums XOR shields to a boundary,
  and `Rule30AntitheticGreenAndTauberian.antithetic_null_green_and_western_cone_identity` relates centre
  discrepancy to western charge. Lowry's `Rule30ControlledResponse.responseEq_two` and
  `Rule30ResponseWidth.singleton_response_minimum_width` give the response and width implications of
  [the four-top identity](research/phase2/representation/aggregate/cost.md). Cappallo's
  `Rule30CheckerboardLock.back_clean` gives the checkerboard inverse behind the local tie test.
- **Found by:** R201–R205 searches of the project record, kit index and public sources. Searching for
  negabinary and tripling alone misses Four Russians, ternary bond, response, circulation and checkerboard.
- **Credit:** boundary tabulation and the trit are known. The signed rectangle follows from R200's
  `local_balance`. The five-child observation in `last_mark` is checked directly on seven parent bits.
  No priority claim for the general method.

## P141 · 2026-12-16 · Moving counts, masked repeats and the clock in the correction sums

- **Ours.** R211–R214, [the prize tests](research/phase2/representation/bridges/README.md),
  KERNEL CHECKED. The estimate supplier is a PROOF-SKETCH. No priority claim.
- **Known.** At kit `2ec3951`, replayed at `ea4a457`, Mamaladze's
  `Rule30MaskedRepeatLags.singleton_observed_repeat_bound_succ` bounds a repeated centre and OR
  observation of length L≥2 by L+1≤later start, using the observation from `Rule30GapRepetitions`.
  S43's `Rule30DrivenLogWindow.leftmost_masked_margin_log_three` gives the logarithmic improvement
  at fixed lag. Cappallo's `Rule30CheckerboardLock.pre_clean_cell` is a checkerboard inverse
  precedent. `Rule30SourceTransitions` gives `singleton_middle_bounded_iff_period_two` and
  `bounded_iff_alternates`. I406's `DamageReadout.named_flip` gives the time derivative on the west,
  including the centre. Its `problem1_iff_single_flip` already counts consecutive damage parities.
- **Known.** Quint and Gemini's `Rule30DilationAndHigherMoments.moving_dilation_and_rational_shell_equivalences`
  tests balance at each fixed integer dilation ≥2. Their `Rule30TuringReductions` proves
  `hard_shift_and_eventually_eq_iff`, `computes_pairOpMachine` and the cumulative black-count
  parity reduction, and `Rule30LinearSpeedup.problem3_unit_slope_and_quantifier_equivalences` reduces
  linear time to n+1. The equivalents module `BoundedRemainder` already gives Problem 1 from
  balance and unbounded prefix discrepancy. Cappallo's `Rule30DiagramAutomaticity` supplies
  `finiteKernel_of_isAutomatic2D`, `per_of_finiteKernel` and `big_index` for the ordinary diagram.
  The depth argument uses `Rule30ConeCube.d` and `Rule30RightPeriods.per_step` and `no_three`.
- **Found by.** R210–R214 searches of the record, kit, portal, PRs and literature for negabinary,
  tripling, 101, rounded carries, checkerboard, sliding windows, BoundedRemainder, single flip,
  masked repeats, shell counts and machine reductions. Signed-digit terms alone miss the window
  and prefix results. Sliding window found I404 leading to I406.
- **Credit.** The repeat, balance and machine tools are imported. The five-place reader, free
  initial colours, finite two-column odd-count bound, exact divisibility-class tests and
  disjoint-pair damage interpretation specialize and combine them. The marked diagram result
  transfers the ordinary clock through the 101 projection with a sharp one-depth loss.

## P142 · 2026-12-16 · Jen's masked form and the binary reading of a signed row

- **Ours:** M281 (claudeM5), KERNEL CHECKED, in the
  [second-reading note](research/phase2/representation/second-reading/README.md):
  - the binary digit of S45's row integer at the depth of site $i$ is the cell there, corrected by the depth
    parity of the first black cell to its east;
  - the white run east of a column obeys a five-case law;
  - column $i+1$ is decoded from column $i$ and the run parity;
  - column $i$ and the binary digit are never both eventually periodic, at any site;
  - the forcing leg at the centre is equivalent to Problem 1;
  - `masked_obstruction` and `window_periodic`.
- **Known:**
  - Jen 1986, through the kit's `Rule30Jen.not_adjacent`.
  - The kit's `Rule30MaskedJen.masked_jen`: if column $i$ has period $P$ from $T$, column $i+1$ is not
    $P$-periodic from $T$ on column $i$'s white times. With the white-tick decoding it gives the coexistence
    theorem in a few lines (`not_both_periodic'`). `Rule30FiniteMaskedJen` carries it to every configuration
    with a leftmost black cell.
  - Portal R30-20261130-2a093b reads centre runs through the nearest eastern black cell (`white_order`).
  - Portal R30-20261204-2d9ea1 has the step after a black eastern cell (`actual_east_if_black`), the case
    $\ell=0$ of the run law.
  - Portal R30-20261124-6af182 proves one-phase aperiodicity under an alternating centre for local
    observables: Lowry's source net and the odd kicks.
  - The sign of a base −2 numeral is that of its top digit, and R204's offset $L_n$ converts base −2 to
    binary. Both are standard.
- **Found by:**
  - A KIT-INDEX grep for "sideways" and "column i+1" found `Rule30FiniteMaskedJen`, then `Rule30MaskedJen`.
    `find_known` on binary digit, white run, run parity, second reading, two readings, ordinary binary and
    first black did not reach the masked form; "masked" and "or column" do.
  - The portal (619 entries, 18:58 UTC) was searched for binary digit, white run, run parity, masked,
    negabinary, base −2, first black, two readings, second reading, right-permutive and eastern neighbour.
  - The kit's open PRs and a web search found nothing on a binary reading of the signed row.
- **Credit:**
  - The conversion is R217's (gptM5), proved here.
  - The run law and the decoding are elementary.
  - The coexistence theorem is a new statement as searched, and a short corollary of the kit's masked Jen.
  - The forcing equivalence follows at once.

## P143 · 2026-12-16 · Aperiodicity of the two separate phases of a signed row reading

- **Ours (R218–R219).** [One phase](research/phase2/representation/one-phase/README.md) proves that
  under eventual singleton alternation each phase of the ordinary digit of S45's integer must be
  aperiodic and that aligned 20-tick counts miss the middle. An interior threshold works. The
  observation of just sites 2, 4 and 6 allows arbitrary ties (Lean). Its interpretation at
  $i\sqrt2$ is a hand deduction. A separate three-symbol event decoder works for arbitrary rows
  at fixed moving depth (Lean).
- **Known.** M281, [P142](#p142--2026-12-16--jens-masked-form-and-the-binary-reading-of-a-signed-row), supplies the digit
  conversion, the run law, and the all-tick obstruction. Herbert and collaborators' kit
  `Rule30AlternatingArrivals` (`closedSet` in its tables, `clean_of_set`, `gate_not_periodic`,
  `both_phases`) and `Rule30UniformEntry` (`uniform_entry`) supply the 777 windows from sample
  35, the kick constraints and Lowry net and shell results. See R30-20261124-6af182. Prior
  R193–R200 supply the row polynomial. [zfp step 5](https://zfp.readthedocs.io/en/release1.0.1/algorithm.html)
  uses the leading zeros of negabinary. [Kátai and Szabó §1](https://acta.bibl.u-szeged.hu/14536/1/math_037_fasc_003_004_255-260.pdf#page=1)
  discuss negative and complex radices. These representation facts are standard.
- **Found by.** R218's record search, extended to pair masks, adjacent pair, 11 and 101, two masks,
  one bit memory and mask histories. Negabinary alone misses the kit's one-phase work. The useful
  terms were alternating, phase, odd kicks and uniform entry. Reviewed the portal list and open
  PRs, including [#694](https://github.com/WolframInstitute/Rule30PrizeKit/pull/694) on autonomous
  elementary factors across every input row. Our decoder receives new events at each tick.
- **Credit.** The kit's windows, entry, gate theorem and M281's conversion are used directly.
  The new work here is the transfer to these observations, their finite or periodic alternatives,
  the count and the separate event channel. No novelty claim about negative or complex bases themselves.

## P144 · 2026-12-16 · The motion of the leftmost difference and the seed's white diagonals, under a signed reading

- **Ours (M282–M283).** [One flipped bit in base −2](research/phase2/representation/damage-pyramid/README.md).
  The signed damage integer obeys S45's law with the 101 marks replaced by their change. Its sign is set by the
  leftmost difference. It changes only at advances over black and one-site retreats, with factors 4, −4, 2 and −1 on
  the deepest term (Lean). So the frontier note's programmed fronts keep one sign (hand composition; computed on
  1,020 pairs). A flip just inside the seed's white diagonal D399 rides west at speed one, and its sign reads D398
  (computed, post hoc).
- **Known.** The motion of the leftmost difference has several sources:
  - Wolfram 1986 §5, the one-step west advance;
  - kit `Rule30RootedFront` (`mis_left_front`: the front advances exactly when the common cell west of it is white);
  - kit `Rule30ErrorEdge` (`heal_iff`, `edge_stall`, `edge_heal` and the jump laws, in left-diagonal coordinates;
    portal R30-20261105-0c74ef and R30-20261112-bf2edf), with its extension R30-20261112-ba869b;
  - rule30-open's `Diagonals.OnsetEdge` three-case law, read through the archive.

  All of these are XOR statements; none tracks which copy is black. Other known results used here:
  - the copy phase on programmed fronts, from our frontier note (`FrontReturns.lean`);
  - the seed's white left diagonals D2, D7, D28, D399, D53207, D58286 and D87866 (kit `seed_white_black`);
  - their periods (`D_evper_pow_whiteCount`);
  - a flip running west while its gate cell is white, the Mahler bridge note's straight ray;
  - S45's finite tick (kit PR #680), copied into the Lean file;
  - the popcount identity, which is the row polynomial at 1 (R193–R200; the kit's `cluster_evaluation` for the
    cluster form).
- **Found by.** find_known was run on damage integer, signed damage, damage sign, copy phase, two-state,
  leftmost difference, negabinary damage, sign of the difference, Lyapunov, front sign, hole change, popcount,
  advance over, retreat, copy and error edge. After the refuted prediction it was run on eventually white diagonal,
  white diagonal, frozen diagonal and 399. "Damage" and "negabinary" missed the white-diagonal entries; "error edge"
  and "retreat" found the motion law. Also searched: 621 portal entries, 19 open kit PRs and two web searches. Only
  XOR treatments of damage turned up (Wolfram, Shereshevsky, Tisseur, Baetens and Gravner).
- **Credit.** The motion trichotomy, the white diagonals and S45's identity are used directly. New here: the sign
  of the signed damage and its one-tick law, the identification of the frontier's copy phase with the depth parity,
  and the growth comparison with tripling.

## P145 · 2026-12-16 · The endpoint of the ordinary-reading test

- **Ours (R220, R223, R225).** [How close must the ordinary count get?](research/phase2/representation/bias-return/README.md)
  A logarithmically growing loss in the oriented ordinary-digit budget under eventual alternation.
  Includes a signed count of temporal 11 at +1, two-column bounds and the effect of free western bits.
- **Known.** M281 and R219 give the borrow and pair laws. The alternating arrivals and uniform
  entry results give the five-sample constraint. Lowry's `Rule30LateObservation.all_phases`
  bounds a repeated rotation of 10000 on white centre ticks. `Rule30DensityMargin` uses
  growing losses at **other** count corners. `Rule30TemporalPairs` tests the parity of
  different temporal pairs. `Rule30PeriodTwo.normalize` handles the constant case as well.
  `Rule30LightCone.evol_flip_leftmost` and `Rule30Realization.seed_perturbation` concern the
  actual cell. `Rule30SourceDensityCorners` supplies the seven-site field in §5.
- **Found by.** R220's record, then find_known on even black runs, even-length black,
  signed count, odd run, 11 pairs, both parities, RunStarts and Rule30TemporalPairs. Kit
  hypotheses checked at 0d63a41. Portal and PR review through #697, and literature checks
  on Rule 30, negabinary and bias.
- **Credit.** Lowry supplies the seed-specific obstruction to exact saturation. Turning it
  into a full-prefix margin, the two count tests and their application to the ordinary
  observation are this block's work. The unbounded return is open.

## P146 · 2026-12-16 · Signed fronts, discounted marks and whole-map decoding

- **Ours (R221–R226).** [S46 review and extension](research/phase2/representation/damage-review/README.md).
  Correction to P144's summary. The four short multipliers are right. Longer retreats
  can reverse sign too. The later read gives a formula for every distance, a family
  attaining both signs, the ride bound, the convergence test and sharp whole-mask counts.
- **Known.** [Wolfram 1986 §5](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=14)
  treats propagation of differences. `Rule30RootedFront.mis_left_front` (R30-20261112-ba869b)
  and `Rule30ErrorEdge` (R30-20261105-0c74ef, R30-20261112-bf2edf, earlier
  R30-20261105-7fe916) treat motion and healing. `Rule30EdgeLocation` already uses
  the packed 501→509 return. See also P144 and `Rule30SeedLeftSide`. S45 (#680) gives
  the tripling formula, recurrence within nine spatial sites and a decoder with a terminal
  state. [R193–R200](research/phase2/representation/limits.md) used a full cycle of masks.
  `Rule30SignedClusterInverse` concerns evaluation, `Rule30FlipReachEntropy` concerns reach.
- **Found by.** Records R220–R224. Kit 0d63a41, portal list through 21:24 UTC (624),
  22 open PRs including comments and diffs through #697. Literature search for Rule 30,
  101 reconstruction, signed damage, tripling, leftmost error, negabinary.
- **Credit and chain test.** Use M283's sign law with the explicit long-retreat
  qualification. The signed-distance rule covers every retreat length. The decoder
  distinguishes arbitrary rows at all widths in nine ticks and a single change in six,
  with sharp lower witnesses. These differ from the spatial band results. The quantitative
  estimate covers every finite discrepancy. No matching result or parameter chain found.
- **At assembly (M284, 22:30 UTC).** Kit main `84fcad7`, which now holds S45 as `ddc64a9`; the 16 modules added
  since `0d63a41`, the nearest being `Rule30ElementaryFactors`, `Rule30LateDiagonalRank`, `Rule30PairProjection` and
  `Rule30DeepPairProjection`. Portal 624 entries at 22:29 UTC, the nearest R30-20261103-e660e4 (an XOR healing
  bound). Kit open PRs 11, through #703, the nearest #696. Condrey's `Rule30SourceObservables` recovers a four-cell
  band from eight ticks of three adjacent `10` sources; S46 reads whole rows from whole `101` maps. No match, no
  chain.
- **At packet b (M285, 11:04 UTC).** After R228's bounded search (kit `ff51288`, 649 portal entries, five open PRs,
  #714 a different observation): the portal still has 649 entries, newest 09:47 UTC; kit main still `ff51288`; the
  same five open PRs, #632 bounding runs of a nondeterministic presentation and compiling diagonal carries. No
  match.

## P147 · 2026-12-17 · Constant runs, western recovery and the eastern input

- **Ours:** [R230–R234](research/phase2/representation/centre-split/README.md), a four-part reading of one row.
  Kernel checks cover the change of western coordinates, the equivalences for two and three runs and the
  sharp seed example. The signed formulas are PROOF-SKETCH, the finite inverse checks COMPUTED.
- **Known:** Kit `16a7c7d`. Perez Morales's `Rule30CenterRuns` and onebluecloud's `Rule30RunReadoutFactors`
  (`black_order`, `white_order`) give the constant templates and orders in ordinary binary. The latter credits
  David Condrey's templates. We used the kit source and [the abstract](https://arxiv.org/abs/2609.09431).
  Quint's `Rule30NullStokesAndTwins.eastern_pinned_western_bijection_and_antithetic_involution` fixes the
  entire east. The kit's `Rule30FiniteBlackRuns.nine_black` forces 01. Cappallo's `Rule30WhiteEighteenWall`
  (`seed_of_black`, `black_run`, `white_run`, `white_val`) gives the short delays after a long black driver
  at +1. Nersissian after Söderman's `Rule30DepartureClock.orbit_rounds` advances an odd departure under a
  white boundary. Bair82's `Rule30OddEdgePeriods.five_mul_prefix_exp_le` bounds the clock used here.
  R145 gives the seed's 16-return comparison.
- **Found by:** `find_known.py` for run lengths, RunReadoutFactors, NullStokes, DepartureClock, WhiteEighteenWall,
  settled wheel, black driver and related terms, followed by the Lean statements. “Right contexts” missed
  the fixed-east bijection.
- **Credit:** Constant templates and recovery with a specified east are known, reproved here. Our extension
  allows the east to vary, gives the entire western row through a change by a clock with at most three
  extra digits, and reads the next eastern distance by comparison with five rational numbers and finite
  inverses. [Scope and links](research/phase2/representation/centre-split/arithmetic.md). No priority claim.

## P148 · 2026-12-17 · Western references and visibility

- **Ours.** [R235–R238](research/phase2/representation/centre-split/families.md). Kernel checks cover
  the exact visibility test, unrestricted continuation, branching certificates, one recurrent reference
  per prescribed seed residue, alternating words that transmit a whole word with no pin/east input,
  a period bound in the length of the alternating part, and the four-row test for alternation.
- **Known.** Kit `a8c240a`. Lowry’s `Rule30MarkedGaps.Mark` and `problem1_of_marks`, restart visibility,
  Amaral’s `Rule30MarkedGapsBarriers`, our I321 and N49. The advancing difference and the black
  comparison are in `Rule30DrivenLeft` and Kurtuluş’s `Rule30SamePhaseFork.no_fork_of_centers`.
  His `Rule30LateForks.unbounded_widths` is the input for recurrence. Quint’s
  `Rule30NullStokesAndTwins` gives the bijection after fixing the east. Compare bair82’s
  `Rule30SevenCellChannel` for a finite-lookahead bound. Black shields are in `Rule30BlackRuns`,
  `Rule30FiniteBlackRuns`, Bosdure’s moving-endpoint argument, Quint’s `Rule30MultiStrainHealing`
  and bair82’s `Rule30ZeroMaskVacuumAncestry`. See P42–P44 and P147. The eight-site return is
  placego L1143 (GC2026–2028). The triangular doubling mechanism belongs to the edge clocks,
  compare `Rule30OddEdgePeriods`. The nine gap pairs and uniform entry are already in
  `Rule30AlternatingArrivals` and our `Rule30UniformEntry`. The quantitative defect comparison
  uses `Rule30QuantitativeMaskedJen`.
- **Found by.** `find_known.py` for gap, masked fork, reference, first mismatch, forced white, same
  phase, late fork, checkerboard, moving endpoint, universal word, western preimage, tree automorphism,
  gap pairs and related terms, then the Lean hypotheses. Searching 01010100 missed L1143’s reversed
  physical order `a0101010`. The explicit eight-step formula was found by checking the archive.
- **Credit.** The black comparison, eight-step identity and shielding mechanisms are known, reproved
  here. We use the kit’s late forks and uniform entry directly. The family conditions concern a
  common recurring branch, conditional white visibility and a western code uniform over the whole east.
  The repetition bound concerns the code as a function of stripe length. No priority claim.
- **At review (M288, claudeM5).** Kit `ba41cd1`, portal list of 17 December 16:11 UTC (652 entries).
  These hits were not cited above, and none matches a headline:
  - Nersissian and Söderman's `Rule30DepartureClock` (`orbit_rounds`, `orbit_dyadic_clock`) and
    `Rule30ThirdDeparture`, [R30-20261217-34ff5e](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-34ff5e)
    and [R30-20261217-076bb5](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-076bb5):
    the departure from the alternating third and the dyadic return of its moving-frame tower. This is the
    mechanism of `Rhythm.code_repeats`, read here through the shield at the centre.
  - `Rule30ZeroBoundaryStripe`: the stripe fixed point and the inward motion of the first deviation
    (`first_defect_step`, `first_defect_hits`, `first_defect_phase`), as in `Stripe.erode` and `departure_iff`.
  - Cappallo's `Rule30StripeWall`, with `Rule30NineBlackWall` and `Rule30SevenBlackWall`: eastern stripes after
    long black runs, whatever the right half. This is the readout behind `ShieldWord` and `Code`.
  - bair82's `Rule30CoincidentForks` (earliest-arrival gate law), Lowry's `Rule30MaskedForkRate` (forks under a
    proposed period with opposite white readings) and Kurtuluş's `Rule30DrivenRightCode` (the first code
    difference is the first separable output). These are the nearest results to `visible_iff`, `forever` and
    `hidden_in_every_phase`.
  - A vocabulary form of `reference_block`, at most `2^(10+n/4)` late western words under alternation, is
    weaker than Kurtuluş's `Rule30DrivenSevenCell`, whose base 63/53 is below `2^(1/4)`. It was dropped.

## P149 · 2026-12-17 · Recurrent western limits and the exact period of the alternating code

- **Ours.** [R239–R240](research/phase2/representation/centre-split/proposal/README.md), continuing P148.
  For each age residue, one limit word has other limit words branching off at unbounded depths, with
  one common arrival colour. If the centre is eventually periodic, one white arrival phase hides
  actual splits at every depth beyond every age cutoff. The pairs can change. Independently, for
  h ≥ 1 the whole shielded code repeats in the stripe length K exactly at common periods of the odd
  edge prefixes of width h+2. The maximum least period is attained and is independent of admissible K.
- **Known.** At kit `ba41cd1`, Kurtuluş’s `Rule30LateForks` already rules out a finite list of late
  western prefixes at all widths and gives quantitative witnesses. Jen suffices here. Compare
  [Kopra, published Theorem 4.7, p. 9](https://www.utupub.fi/server/api/core/bitstreams/eeb04919-9fa7-443b-998f-032fab664a41/content#page=9)
  after reflection, and `Rule30Equivalents.LimitPoints`. Kopra's finite-window argument already
  bounds the periods using the number of limit points. We formalise the common period and converse
  for a site-dependent interior with free boundary. We use this for bounded-wait samples of the seed.
  Quint’s `Rule30MorseHedlund` concerns right-special temporal words in the centre.
  [Molina](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261128-c0e466)
  counts recurrent western words. Lowry’s `Rule30MaskedForkRate` places opposite white readings
  before a common block. Here a common block ends in a split and one arrival phase serves all depths.
  The unrestricted continuation also owes the column recovery to `Rule30Realization.column_realizable_unique`.
- **Clocks.** See P148 for the departure clock. Molina’s `Rule30MovingCapAlgebra` already identifies
  finite eastern returns with the OR clock. Herbert’s `Rule30GateClocks`, AIOvernight’s
  `Rule30RecordCharge`, `Rule30RightPeriods`, bair82’s `Rule30OddEdgePeriods` and Herbert’s
  `Rule30UniversalStart` give the underlying edge periods, bounds and opening values. The bridge here
  uses two virtual bits and injectivity of the western code to prove the converse for every h.
  The seven widths illustrate the bridge. No chain found for the uniform statements.
- **Found by.** gptM5 checking M288, kit sources and catalogue, local records, literature, portal
  list at 17:36 UTC and all four open PRs. The [kit catalogue](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ba41cd1/lean/README.md#L882)
  credits `Rule30DrivenRightCode` to Katip Kurtuluş with Claude, ChatGPT and Gemini. Corrected P148.

## P150 · 2026-12-18 · Swapping two gaps and testing the eastern signal

- **Ours (R243).** PROOF-SKETCH. The kit's 98-tick swaps require a physical eastern signal to avoid
  two previously certified obstructions. Together those obstructions exclude all three-block orders.
- **Known.** Tigran Nersissian with Claude, [swap blocks](https://github.com/WolframInstitute/Rule30PrizeKit/blob/1502ba0/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSwapBlocks.lean),
  `tape_GE2FamilyWords`, `triangular`, `macro_lag_breaks` and `eventually_same_reconstruction`. The
  freedom is in a necessary language. [K75, I164 and K77](research/wheel/exterior-tails.md#which-short-readings-can-actually-certify-entry)
  exclude 5555335 everywhere and force trap entry by the last kick in 53535.
  [K56](archive/ledgers/CHAT-LEDGER.6.md#L1722) and [the certificate analysis](research/m9/late-pair.md#L40)
  exclude 355535355553 starting at least nine samples after entry. [R130](research/wheel/block-orders/isolated-wheel-orders.md)
  realised every order of nine isolated-wheel macros. This covers four pairs of macros in any order.
- **Found by** checking the kit source and looking up 5555335, 355535355553, (3, 1, 4) and isolated wheel.
  Searching for swap blocks alone missed the earlier constraints.
- **Credit.** The words and their tests are known. Apply them to the kit family and ask for a sharp
  physical deadline. The 128-tick pairing reuses R130's macros.

## P151 · 2026-12-18 · Forced orders, black tails and near-squares

- **Ours (R246–R249).** [Forced order](research/wheel/forced-choice.md) at W1.
  PROOF-SKETCH, Lean checked. A switch at k against a white tail from n forces a black
  half-line to disappear at a specified location and during a bounded interval. One
  white in each candidate band is a finite certificate. The first switch washes out
  from depth 757. The match test gives an explicit witness against certain increasing
  shortfalls. COMPUTED for the second and third switches.
- **Known.** At kit 0cc30b8, Nersissian with Claude,
  [Rule30PeriodTwoSwapBlocks](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0cc30b8/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSwapBlocks.lean)
  for the canonical inverse, packed comparison, tail criterion and erasure in the
  98-tick family. Lowry with Codex, `Rule30ResetSwapCore` for comparison of adjacent
  columns and `Rule30AgedLeftDiagonals.uniform_period` for onset. The black-tailed
  preimage description is [M36](archive/ledgers/CHAT-LEDGER.2.md#L429), also used in
  [every k](research/m29/every-k-chain.md). See R178 for the finite edge decision.
  Herbert with Claude and GPT, `Rule30ZeroWallDiagonals.freeWord_bounded_lag` and
  `Rule30ClockNearSquares.corollary_F`, already exclude unbounded lags at fixed slack
  for the constrained free word and the visible bits of a physical clock respectively.
  Antipov with Codex, `Rule30WhiteRunLogMargin.no_black_strip` supplies the strip
  bound. The band argument here uses the zero-wall recurrence and that bound.
- **Found by** reading these kit files after searches for swap blocks, resets, aged
  diagonals, bounded lag, near-squares, inverse erasure and finite ancestors. Searching
  for “black ray” missed M36, which calls this a cut.
- **Credit.** Known, reproved here for the OR step at the cut. Credit the packing,
  erasure method and clock inputs as above. The contributions studied here are the
  128-tick bounds, the switch window, the finite test and the forced-position
  application. No priority claim.

## P152 · 2026-12-19 · Age labels, white phases and the price of a common label

- **Ours (R250–R257).** [Research index](research/phase2/tensor/README.md). Local Lean results
  on separated reports, five staggered copies, the alternating and 0001 clocks, and any
  self-dual report of an aligned diagonal. Proof sketches on the price of these observations.
- **Known.** Kit at `e03ad56`. Jen's uniqueness and inverse step are in Rule30Jen.
  Rule30MaskedJen.window_jen and Rule30FiniteMaskedJen.window_jen_col use the finite left edge.
  Rule30QuantitativeMaskedJen gives the doubling argument. Rule30WesternReferences.Visibility
  (digit_iff and prefix_iff) identifies the first differing digit. Rule30RepeatRecurrence.mask_bound
  and Rule30MaskedPacking.cycle_packing concern the diversity of cycle masks. Bair82's
  Rule30SevenCellChannel.genuine_channel_bound controls short masked histories. Rule30MirrorPairs
  and Rule30MirrorRecovery use related recovery tests with different reports.
- **Clock inputs.** Nersissian's Rule30WhitePhaseComplexity.simultaneous, refineBoundary, strip
  and low_iff, Rule30ExitPhase and Rule30BerlekampMassey give phase selection, exit signals and
  recurrence bounds. The first live phase after a regular phase gives a different choice.
  Rule30PeriodTwo, Rule30WesternTrace and Herbert's Rule30WesternPeriodTwo already control
  western structure and falls under alternation. Rule30PeriodFourCoupledEntry.coupled_enters_0001
  forces a white first neighbour at late block starts. Rule30PeriodFourSkeleton.skeleton_0001_explicit
  supplies the stronger actual-orbit restrictions. For moving rays see Rule30RightPeriods,
  Rule30LateDiagonalRank and Rule30ConeCube, as detailed in [the note](research/phase2/tensor/right-rays.md).
- **Outside results.** [Bugeaud and Kim, Theorem 2.3](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=4)
  gives the repeated-word threshold, known and reproved here in the direction used. OpenAI's
  [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026),
  Theorem 1.1, and [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026),
  Theorem 1.1 and Corollary 1.2, give the price of shared indices and its stability. The upper
  bound adapts the Behrend sphere construction to a perimeter cycle.
- **Found by** the owner's papers, kit and portal search, the PR survey and the terms recorded in
  R250–R256. Searches for phase copies and six copies missed the pertinent results. White phase,
  WesternTrace, the first differing position, 0001 and the individual kit names found them.
- **Credit.** The inverse rule, mask separation, skeleton and price theorems are inputs. Our
  application tracks shifted single-site observations, common changes, and class projection
  followed by random sign contractions in a growing placement. No priority claim.

## P153 · 2026-12-19 · Sparse clocks and forced diagonal changes

- **Question.** R258–R266 asked which eventual periods of the centre a simultaneous
  diagonal change can exclude. [Study and tables](research/phase2/periods/README.md).
- **Earlier ingredients.** [P152](#p152--2026-12-19--age-labels-white-phases-and-the-price-of-a-common-label),
  the kit's masked Jen theorem, period-two golden restriction, period-three and four
  skeletons and gate prohibitions supply the observations. Antipov's sparse-white
  recurrence and @jangsa's five-pair relay and moving wall supply the backwards count,
  short tests and strip agreement. Sources and bounds are in
  [the sparse note](research/phase2/periods/sparse.md). K148 counts horizontal white
  cells. Here the count is vertical within one repeat.
- **Finite strips.** M233 and K114–K116 checked small clocks. The kit has single,
  stratified and layered strip certificates. Periodic-output components may already be
  removed in layers. We use cyclic classes and extend every remaining variable component
  one column at a time. [Dyer](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-cacfbd)
  left 81 two-run pairs. [The audit](research/phase2/periods/recurrent.md) identifies
  six prior exclusions inside them, including Molina's ladders. [PR #751](https://github.com/WolframInstitute/Rule30PrizeKit/pull/751)
  improves the padding thresholds for five, six and eight consecutive blacks to 8, 14
  and 16 respectively, all outside the remaining ranges for those runs.
- **Difference.** We sharpen the history bound from K+1 offsets to K, prescribe lags,
  check the 47 and 82 period ceilings in Lean, and use two separate occurrences of
  a change to cut the same clock into bounded arcs. The finite computations exclude
  five additional two-run pairs relative to the sources checked. The 602-word census
  includes the kit's 30, so 602 is a test total. No general priority claim.
- **Found by** searches in R258–R265, including the literal cyclic words, TwoRunR,
  sparse white, pulse relay, wall potential, recurrent masks, padded words and
  the portal's larger tables. Kit main `336d661`, 680 portal entries and 11 open PRs.

## P154 · 2026-12-19 · Diagonal reversals and two missing words

- **Ours.** R271, [S49](research/phase2/tensor/proposal/README.md), Lean checked. A sharp
  self-duality criterion on realizable white records for a free east input. Full evolution
  lets earlier cells determine some reports. Even the reduced mask cannot eventually repeat
  alongside the single-seed centre. Arbitrary prescribed sets of cycle offsets force
  recurrent reversing differences under a history cap.
- **Known.** [Quint](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261106-5b95a1),
  `Rule30DrivenLeft.L_neg_flip_of_col_neg1_top_flip`, already propagates the first difference
  through each depth. `Rule30DyadicSeparation.mirrored_windows` separates both neighbours.
  [Orchard Math Daily](https://math.orchardai.ai/uploads/?id=1884371058283150) found exactly
  the missing words 00100 and 11011 by enumerating a moving diagonal. They read identically
  backwards. See [the comparison](research/phase2/tensor/proposal/prior.md) and P152–153.
- **Found by** the kit, portal, PR and literature screens. Self-duality and observer searches
  alone miss the Orchard match. Searching both literal words with Rule 30 and diagonal found it.
- **Credit.** The five-bit exclusion is known, reproved here. It illustrates the distinction
  between self-duality on realized inputs and on all inputs. No headline for that example.

## P155 · 2026-12-19 · Omitting readings with growing memory

- **Ours.** M297 and [R273–R274](research/phase2/tensor/s49/release/revision/README.md). Exact omission on
  full histories via eastern starts, a verified finite search, a plateau at memories two and
  three, and aperiodicity with growing lookback and arbitrary replacement bits if the centre repeats.
- **Known.** [Molina and collaborators](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-2d9ea1)
  give the forcing step at memory one in `Rule30OneColumnCapacity.actual_east_if_black`.
  [#748](https://github.com/WolframInstitute/Rule30PrizeKit/pull/748) compares mirror pairs.
  [#760](https://github.com/WolframInstitute/Rule30PrizeKit/pull/760) reads the past centre
  from eastern rows. See also P154, `Rule30MaskedAnchors` and `Rule30DrivenRightCode`.
- **Found by** checking kit main 946f547, the 685 portal records and 15 open PRs with
  31 discussion comments and 95 file records. No match found for the combined claim.
- **Credit.** The separate four-logarithm proof uses
  [bair82’s seven-cell bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/946f547/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean)
  and a rate comparison following
  [Kurtuluş](https://github.com/WolframInstitute/Rule30PrizeKit/blob/946f547/lean/Ruliology/CellularAutomata/Rule30DrivenSevenCell.lean).
  The portal argument counts white dates and does not depend on these modules.

## P156 · 2026-12-19 · Restart costs, compulsory reports and reusable histories

- **Ours.** [R277–R278](research/phase2/tensor/growth/README.md), local Lean checks.
  Bound the number of successful restarts and count how many starting dates an unusually
  long reading can rescue. Link compulsory reports to first centre effects of eastern edits
  and solve the resulting equations on normalized records. These are follow-ups to S49.
- **Known.** P154–155, Jen's edge argument, the kit's first-disagreement results and
  [S49](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-db3601)
  supply the edge, reversal and determination tests. [I246](research/rule4/k84/gptIntel-k84-continuation.md)
  counts alternating gate words. [K118](research/phase2/wall4-front/gate/README.md)
  studies damage from individual flips. Rule30TwoColumnNotRegular concerns unmasked
  columns across all histories. [Two adaptive mirror readings](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-2e884e)
  address finite-state delayed decoding of four comparisons.
- **Found by** searching the prior-art and kit records, portal abstracts and headlines
  (686 entries), and open PRs (13) for channels, memory, omissions, forecasts, damage
  and periods. The searches by result missed a reusable definition in S49. The
  [maintainer](https://github.com/WolframInstitute/Rule30PrizeKit/pull/765#issuecomment-7874111037)
  identified [Lowry's History](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30LateObservation.lean#L34).
  The pointwise form is also Rule30CoincidentForks.IsR30, previously flagged on #719.
- **Credit.** Use Lowry's definition in the kit revision. The coefficient four uses
  [bair82's seven-cell channel](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean)
  and the R274 rate comparison following Kurtuluş. The strip coefficients are computational.
  The finite parity test uses ordinary binary equations on a graph. No priority claim.

## P157 · 2026-12-19 · Parity at every modulus, physical switches and coalescence

- **Ours.** [R281–R283](research/phase2/tensor/network/README.md). Simultaneous stabilization,
  fixed versus phase-dependent observers, common opposite records, the event-specific
  first-arrival criterion, complete mergers and a finite threshold at depths 6, 7, 8.
- **Inputs.** P154–156, S49, R277–278 and bair82’s
  [seven-cell channel](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean)
  supply the tests, reversals and count. [Molina’s black-image ancestry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30PeriodicRightPreimage.lean)
  supplies the period after the new last-black observation. Rule30RightPeriods concerns periodic
  right halves. I417 uses east-to-west changes for an ether disturbance. K120 and Rule30EntropicBorders
  distinguish actual spatial launches from freely supplied temporal boundary words.
- **Scope.** Standard finite graph colouring, finite intersection, prefix compactness and
  the Baire argument carry no novelty claim. [Cappallo #766](https://github.com/WolframInstitute/Rule30PrizeKit/pull/766)
  counts missing short inverse resets on spatial tails outside an exceptional set. Measure
  alone does not settle the ordinary seed. R280 records the archive and kit search.

## P158 · 2026-12-19 · Visible changes, resolved intervals and adaptive east

- **Follow-up.** [R284–R286](research/phase2/tensor/visible/README.md). Locate one endpoint
  of a branching pair inside a repeated interval, classify it and force a visible western
  difference if all readings in that interval are dispensable. At fixed memory a centre
  period would bound the gaps between compulsory readings with actual partners.
- **Inputs.** P154–157, [Rule30MaskedJen.window_jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean),
  S49's eastern test and bair82's Rule30SevenCellChannel through R274. Quint's
  [Rule30MorseHedlund](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30MorseHedlund.lean)
  already gives the centre-only right-special equivalence. Kurtuluş's Rule30LateForks
  and Rule30SamePhaseFork treat spatial matches. Rule30CoincidentForks studies simultaneous
  arrivals. Rule30Orbit.Leading already gives a spatial comparison criterion.
- **Controls.** Rule30Realization, Rule30LightCone.evol_flip_leftmost and
  Rule30CoupledEmptyRight give the background for the free-west controls.
  The S22 and kit vocabulary arguments predate the multiplicity estimates.
  [Feedback](research/phase2/tensor/visible/feedback.md) allows the driver to respond
  causally to the earlier eastern observations. Its certificate is computational.
- **Search.** Both prior-art files, kit, portal, ledger and open PR descriptions under
  same past, joint past, right-special, controller, finite-state predictor, bounded gaps,
  skippable, adaptive driver, terminal forks and EastFixed. A short web search for
  Rule 30, skippable readings and right-special factors gave no priority evidence.
  No independent priority claim.

## P159 · 2026-12-20 · Nested partners, counting cancellations and delayed arrivals

- **Follow-up.** [R287–R292](research/phase2/tensor/forcing/README.md). M304's
  `periodicCancel` and the kit's Rule30MaskedJen.window_jen are the starting
  pairwise statements. P158 and R285 supply the two resolved loops and the
  fixed-face argument. Western reconstruction is Rule30Realization. Classical
  finite pigeonhole, prefix-code and entropy reasoning underlie the iteration
  and the family and cost bounds. The repeated-reading order mechanism has an
  earlier moving-reader version in [Observers](research/phase2/representation/observers.md).
- **Kit overlap.** Rule30CenterRuns and Rule30BlackRunErosion give mixed dyadic
  windows. Rule30WesternPhaseReturns concerns western return lags. Read
  Rule30CoincidentForks, Rule30SecondArrival, Rule30Orbit/Leading,
  Rule30Orbit/Mirrors and Rule30PeriodicBirthCounterexample before attributing
  a new arrival result. The calculation here keeps two full prefix histories
  and permits several delays. The torus is a kit control.
- **Search.** Prior-art files, kit, portal, open PRs and ledger under first
  split, hidden, Kraft, prime, pressure, east prefix, cancellation race,
  Thue–Morse, nested, common profile and first collision. The arithmetic
  return note uses [Bertrand’s postulate](https://mathworld.wolfram.com/BertrandsPostulate.html).
  No priority claim or submission review.

## P160 · 2026-12-20 · Predictor components, return gaps and finite deadlines

- **Starting point.** [M305](research/phase2/tensor/predictor/README.md), R288, R290,
  R286 and S49. The prefix tree, repeated selection and predictor implication
  were already here. [R293–R298](research/phase2/tensor/returning/README.md) use one fixed opposing
  visit, separate whole markers from subsets and shift an actual return to
  preserve the first opposing records.
- **Overlap.** Rule30MaskedJen.window_jen supplies the deadline for a pair.
  Rule30WesternReferences and SeedLimits.recurring_siblings already give
  recurring departures at unbounded depths in prescribed residues, including
  hidden forks under a clock. The bounds here concern one nested list, its
  offsets and the calendar window sufficient for each finite length. Also
  checked Rule30MorseHedlund, Rule30WesternPhaseReturns, Rule30MarkedGaps
  and Rule30DiagonalWords. The local extension count uses the usual graph
  of recurrent factors. For white bands credit P112 and
  [TriangleGeometry](research/phase2/centre-triangles/geometry/TriangleGeometry.lean).
- **Search.** Project record, archives, kit, portal and open PR inventory for
  predictor, local finiteness, silent sets, first appearance, return gap,
  recurrence, upper density, frequent markers and white intervals. Related
  vocabulary includes factor frequencies and Morse–Hedlund. No priority claim.

## P161 · 2026-12-20 · First entry, initial western cost and eastern recovery

- **First entry.** R299–R305 [report](research/phase2/tensor/onset/README.md). Jen and Rule30MaskedJen
  give the moving-edge obstruction. Rule30ClockEntry treats a last western
  disagreement. Rule30PeriodTwoOnset, Rule30UniformEntry and the finite windows
  have different hypotheses. Compare Rule30TwoBlockCounts on black-child shields,
  Rule30OneColumnCapacity on the XOR identity, Rule30SamePhaseFork and
  Rule30LocalCenterRecovery on western evidence. The centre change identity
  follows immediately from Rule 30. The work here tracks first onset at all lags
  including reversals, and checks wrong trial histories on the actual seed.
- **Controls.** Rule30Realization.seed_perturbation already hides a constant tail
  behind any finite central observation. The exact T, prescribed least p, whole
  observed half-strip and the sharp threshold use the same triangular mechanism.
  Rule30ControlledResponse supplies the eastern aliases. The unrestricted constant
  criterion combines Rule30CheckerboardLock.pre_clean_cell and
  Rule30MultiStrainHealing.evol_altZ_shield_and_two_ninths_invasion. See also
  [Eternal rows](research/phase2/eternal-rows.md).
- **Eastern words.** Start from [S28](research/rule4/s28/strengthening.md),
  especially I376–I378. The earlier linear to O(k log k) gap concerns mean
  prefix length, a different quantity from the exact fixed-history mass.
  Rule30EasternRecovery, Rule30PreimageResetLanguage, Rule30InverseSpatialPeriod,
  Rule30InverseSixBlack and Rule30NineStepQuadruple cover the recovery and
  ancestry mechanisms. The kit's seven-cell vocabulary bound concerns western
  words. Rule30RenewableEasternObservation asks what the centre forces in the east.
- **Search.** Local kit, project index, portal inventory, prior-art files and
  ledgers under earliest onset, last error, last mismatch, entry, preperiod,
  exterior channels, inverse stack, finite imitation, eastern vocabulary,
  checkerboard, prefix mean and predecessor. No priority or release claim.

## P162 · 2026-12-20 · Western demands and finite clock tests

- [R306–R308](research/phase2/tensor/neural/README.md). The inversion and first-difference arguments are
  left permutivity, known and reproved here. See Rule30Realization, R301 and P161.
  M305 and R293–R298 already concern finite prediction on recurrent histories.
- Rule30FactorWindow uses pairwise distinct 26-bit factors to force T+p ≥ 16,359.
  [Dyer and collaborators](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261125-8d0638)
  have a verified bound of 131,055. Here the independent check needs only one
  terminal suffix absent earlier. The 12,583,146 bound is computed. No verifier
  or priority claim. Grouping cyclic predictions counts possible demands at
  one fixed cutoff, with no restriction on later starts.
- Record searched: kit, index, portal inventory, prior-art files and ledgers
  for Core ML, neural network, Z algorithm, terminal repeat, factor window,
  cyclic prefix, Fine-Wilf, trie and western edits.

## P163 · 2026-12-20 · Exterior parity windows, false passes and the eastern pulse word

- [R309–R313](research/phase2/tensor/jumps/checks.md) read M306. EntryStreams and EntryResidual
  in R303 supply both local identities. R300 treats lagged equality of a different
  signal. R281–R283 concern complementary records in the lossless observer problem.
  M306's nonreturn is of a p-letter word in the centre. The new local test allows
  independent p-patterns in overlapping windows, and the return test allows the
  individual reports to arrive on different turns.
- The old test's 010 reset follows from EntryResidual.obstruction. The two-marker
  certificate bounds finite false passes. M306 already singled out 011 by a measured
  maximum and a forcing condition. The five birth patterns specialize Rule30Realization.
- The eastern marker is a consequence of the kit's MaskedJen and PeriodTwo results,
  AIOvernight's PeriodTwoWidth13 and Herbert's TemporalPairs, UniformEntry and
  AlternatingArrivals. The 1100 test reads the existing net parity with four +1 bits.
  Compare bair82's SevenCellChannel and Kurtuluş's DrivenSevenCell for the western
  growth route noted by M306. Search terms and scope in [design](research/phase2/tensor/jumps/design.md).
  No claim of priority or new period exclusion.

## P164 · 2026-12-20 · Frequency and spacing of the compulsory eastern word

- [R314–R317](research/phase2/tensor/eastword/checks.md) use P163 for the marker,
  Rule30GatePulseReturn for its local test, Rule30UniformEntry for the onset
  and nine pairs, and Rule30PeriodTwoExclusions for 225. Placego L1569,
  R69, K77, I178 and R191–192 already supply the ingredients for the eventual
  53-sample maximum. R191–192 also code the gate by the locations of fives.
  The 121-tick consequence is rederived here without assuming the full
  width-43 classification. The width-34 potential gives a mean bound. The
  finite two-exception and separation tests concern transients as well.
- Rule30BlackRuns and Rule30FiniteBlackRuns give the shield. Rule30Realization
  and the kit equivalents Genericity and Mixing supply trace realization,
  the triangular argument and results for generic or typical rows. Here
  Spatial.lean uses the shield to force an arbitrary radius-j block by 11j+1
  centre ticks, giving the dense-orbit equivalence for an individual row.
  [Scope of search](research/phase2/tensor/eastword/design.md). No priority claim.

## P165 · 2026-12-20 · Steering column +1 and the 25-tick threshold for the eastern word

- **Ours:** M307, Lean checked. The half beyond site 1 is the half driven by site 1, so a centre steers column 1 to
  any sequence from any right half. For the single seed, every continuation of column 1 after tick n+1 occurs in a
  configuration that agrees with the seed at all sites ≥ −n and on its centre up to n, including one with the
  word in every 34 ticks and a centre not eventually of period two. The minimum positive overlap shift is 10, so
  arbitrarily late empty 24-tick windows are automatic. Empty 25-tick windows exist arbitrarily late exactly when
  column 1 does not eventually repeat 1001101000. For the seed such a column would make the centre aperiodic.
  COMPUTED: an independent recomputation of R316's two strip bounds.
- **Known:** kit `Rule30DensityControl.realize_stream` and `steer_prefix`: a stream of half-rows obeying the
  interior rule, with its leftmost site free, is realized by one full-line evolution. This is the same steering,
  for the half-strip from site 0. `Rule30Realization.realize` and `seed_perturbation` do this for column 0 and the
  seed's far west. `Rule30Jen.not_adjacent` and `jen` (Jen 1986) give the aperiodicity. `Rule30FiniteBlackRuns`
  (Theorems B and D, `not_eventually_zero_ones_finite`) excludes periodic columns only through black runs of at
  least nine. The spacing of occurrences of a self-overlapping word is elementary combinatorics on words.
- **Found by:** `tools/find_known.py` for realize_stream, steer_prefix, column 1 is free, prescribed column,
  1001101000, eventually periodic column, short black runs, self-overlap and overlaps itself, then reading the
  kit modules. "Prescribed column" finds only P31, about column 0. "Column 1 is free" finds an unrelated
  archive count.
- **Credit:** the steering is known, restated here for column 1 with agreement with the seed. The 25-tick
  equivalence, and the observation that the 121-tick premise contains the exclusion of this periodic column,
  are new in the records checked. No external priority claim.

## P166 · 2026-12-20 · Two neighbouring walks, area and the direction of time

- **Ours.** R319–322, [research note](research/phase2/brownian/README.md).
  COMPUTED in Lean, the finite area difference counts 101 with imbalance
  and endpoints, a mark cannot have a short isolated gap, and a western
  change in a two-frame clip of three adjacent sites defeats reversal. PROOF-SKETCH for the random-row limits, the local covariance
  rank, the two-site Fibonacci count, and the moving observer.
- **Known.** [Wolfram](https://www.stephenwolfram.com/publications/a-new-kind-of-science-future-mathematics/)
  already plotted the centre walk. K83 and the kit at 95a302d, equivalents
  CATALOG §7.11, Mixing.measure_cells and OrbitFrequencies cover fresh
  inputs and separated windows. Rule30P2Bridge.cell_crossCorr_eq_shield_S
  and Rule30NullStokesAndTwins already encode the local sign relation and
  its telescoping on rays. S45 is the spatial 101 correction. The kit's
  LocalConservation and IterateConservation concern spatial cancellation.
  Rule30Prize.no_column_eventually_constant supplies the cofinal changes.
  TemporalPairs already supplies recurrent 011 and 110 in some column
  of every five. No claim to those ingredients.
- **Background.** The Brownian and first-passage limits are classical.
  [Engel, Friz and Orenshtein](https://arxiv.org/abs/2402.13748) on area
  corrections, [Friz, Gassiat and Lyons](https://arxiv.org/abs/1302.2531)
  on the magnetic example, and [Gonzalez, Neu and Teitsworth](https://arxiv.org/abs/1810.07865)
  on the experimental area diagnostic. [Fukś](https://arxiv.org/abs/2312.11377)
  used Rule 30 to drive a separate four-state diffusion model.
- **Found by.** Record searches and checked references listed in the
  [design](research/phase2/brownian/design.md), then kit source searches
  for reversal, time direction, temporal pairs and column constancy.
  The exact specialisations are of interest here. No external priority claim.

## P167 · 2026-12-21 · Fixed-site lives and the whole-row census

- **Ours.** R323–326, [population](research/phase2/population/README.md).
  COMPUTED in Lean, all four events from the counts of black cells,
  runs and isolated whites, equal numbers of left and right births,
  and the 10001 pair with lifetimes L and L+2. MEASURED on the seed.
  PROOF-SKETCH for life chains, moving-strip flux and turnover bounds.
- **Known.** [A070952](https://oeis.org/A070952) records the row counts.
  A110267 indexes their cumulative sum. [S45](research/phase2/representation/s45/essay-draft.md)
  at z = 1 already gives the population formula, known and reproved here.
  Kurtuluş's Rule30RowRunParity gives its mod-two form. The archived K138
  and I455 and the kit's black triangle and Norris shield give the exact
  residual lifetime as the length of the alternating suffix. I420 and
  the centre split give the western prefix equality test.
- **Kit dependencies.** At 95a302d the flip detectors use the antiperiod
  of Rule30RightPeriods and the half-period pairing in Nersissian's
  Rule30RightRecordMaskOrder. Other lower bounds use Rule30LeftUnbounded,
  Rule30SettledBarrierEffective and Galindo's Rule30ConePacking.
  [Detailed credits and argument](research/phase2/population/bounds.md).
- **Found by.** [Record search](research/phase2/population/design.md),
  the kit sources, OEIS, portal index and open PR text. Birth also
  finds unrelated mismatch events. No external priority claim.

## P168 · 2026-12-21 · The ages on the slopes of a white triangle

- **Starting point.** The owner's history map observations, K20 on
  alternating rain, P167, R323–326 and the K138 alternating suffix.
  K139 gives the moving checkerboard construction. GC847 in the
  archive already records the fair start rate of 101. S45 counts
  the same horizontal words for a different purpose.
- **Overlap.** [Wolfram's white-triangle notes](https://www.wolframscience.com/nks/notes-2-1--rule-30/),
  C3 and P112 precede the death-run accounting. Rule30RightPeriods at
  kit 95a302d supplies the right gap and per_23. Rule30FiniteBlackRuns
  and Rule30PulseRelay supply the nine-black implication.
  Rule30FiniteConfigs already excludes eventual constancy.
- **Here.** [Age and shock study](research/phase2/population/rain/README.md).
  Attribute each inside birth to a death run, compute both slopes'
  lifetimes and each site's next flip, give chain ancestry bounds,
  and count tomorrow's flows using three age classes and lost links.
  [Search and tests](research/phase2/population/rain/design.md).
  No priority claim.

## P169 · 2026-12-21 · Countdown, return and temporal flip masks

- **Starting work.** P167–168 and R329 already give the clocks for both
  colours. K138–139, Cappallo and Quint supply the alternating suffix,
  checkerboard advance, lock and speed-four converse. The finite-order
  argument adapts Rule30RightPeriods.per_three. The west-going
  recurrence is Rule30FiniteDiagonals. Dyer's
  [column deadlines](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-19e94d)
  already give the linear white-run guarantee. Rule30FiniteBlackRuns
  supplies nine_black and black_shield. The sharper continuation
  uses Rule30PulseRelay.seven and finite_relay (P42–44).
- **Prior barriers.** Slash Digital Lab with Codex's
  [time differences](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261127-e97216)
  already rules out a fixed elementary predictor on the seed for any
  positive lag. Rule30SampledPairs treats readings of *spatial* pairs.
  Rule30UniversalLeftSide supplies the universal western strip and
  16 phases used here. Rule30Rule210Clock studies the separate
  evolution of Rule 210. Here one application forms a flip mask.
- **Here.** [Clocks](research/phase2/population/clocks/README.md).
  A western word bijection across a clock, caps, a four-state process
  for events, the parity reconstruction and a radius-ten collision
  on every sufficiently late row for any start with a leftmost black.
  The last result takes lag one. It leaves larger radii open.
- **Found by.** [Registered searches](research/phase2/population/clocks/design.md),
  kit 95a302d sources, the 697-entry portal snapshot and web searches.
  Countdown alone missed temporal differences and checkerboard locks.
  No claim of external priority or release review.

## P170 · 2026-12-21 · Screening the work after S49

- **Ours.** [R335](research/phase2/after-s49/README.md) rechecks the scope of R317 and
  the post-death forecasts and event dynamics of R333–334. This narrows P169.
- **Known.** S47's `Rule30WesternReferences` gives the five cases and `break_west`,
  then `two_runs` and `three_runs`. For L ≥ 7k+2 shift S47's origin one site east.
  Its alternating western prefix of length L is the black countdown here. The east at death
  and its next 4k−1 readings follow from `nine_black` and `Stripe.read_next`.
  They suffice for all 4k centre updates. `CodeClock` gives return periods, and
  [R230–234](research/phase2/representation/centre-split/arithmetic.md) already describe
  the skip and second length. Credit S47, Quint's fixed-east bijection and S7. Keep
  R333 as a useful derivation of the forecast. No separate submission for this version.
- **Adjacent results.** R317 should reuse `Rule30EasternRuns.Patch`, `Rule30LightCone`
  and `Rule30ZeroBoundaryBarriers`. S47's `Stripe.diagonal` suggests a shorter forcing
  word. [Molina's #778](https://github.com/WolframInstitute/Rule30PrizeKit/pull/778)
  classifies width-three left-permutive factors on the full shift. Applied to the lag-one
  temporal difference (Rule 210), it precludes a raw local update there. It does not give
  R334's every-late-row obstruction on leftmost-black starts or the enriched event rule.
- **Found by.** Comparing source coordinates and hypotheses at ff3cae9, including the
  S47 stripe being read one site over, plus the open PRs. Searching only for lifetimes,
  deaths or countdowns misses western departures and the left-permutive factor problem.

## P171 · 2026-12-21 · Forcing words for row patches build on realization, genericity and the eight-tick shield

- **Ours.** [M309](research/phase2/tensor/universal/README.md) and
  [S50 packet a](research/phase2/tensor/s50/README.md). For every radius j and target,
  7⌈j/2⌉+2 black centre ticks and then 2j+1 chosen bits force the row patch on −j..j
  in every history, readings and patches correspond one to one, and for each row the
  centre contains every word exactly when the rows contain every centred block,
  arbitrarily late. This shortens R317's 11j+1 word along R335's sketch.
- **Known.** `Rule30Realization` realizes any centre trace by choosing the row.
  `Rule30Equivalents.Genericity` gives generic disjunctive traces and carries the
  seed's ω-limit set onto its centre's, without a forcing word or a per-orbit converse.
  S47's `Rule30WesternReferences.Stripe.shield` is the eight-tick shield used here, and
  `Rule30FiniteBlackRuns.black_shield` with Quint's speed 2/9 (R30-20261202-907516)
  fixes the east for R317's first route. `Rule30ConeCube` (R30-20261103-84a42c) decodes
  fresh digits triangularly from the single-seed cone. `Rule30InverseTreeSync`
  (R30-20261217-c14ca8) finds horizontal words that synchronize earlier rows. Rule 30 is
  known to be transitive, with dense orbits. Credit all of these.
- **Adjacent results.** `Rule30LightCone.evol_window`, `Rule30ZeroBoundaryBarriers.evol_restart`
  and `evol_shift_all` supply the cone and translations, and `Rule30EasternRuns.Patch` is the
  patch. R30-20261218-fabba7, #771, #776 and #778 state different results.
- **Found by.** find_known on about 25 terms, the 697 portal entries of 21 December 16:25 UTC,
  the 25 open kit PRs with their texts, kit main `ff3cae9` sources, and a literature search.
- **Record searched:** KIT, KIT-INDEX, PORTAL, both prior-art files, the ledger, R309–R335 and M307,
  the portal list, the open kit PRs, kit sources and the web.

**R336 release check, 21 December 2026.** In [the checked revision](research/phase2/tensor/s50/release/README.md),
the black run gives the exact hypothesis of S47’s `Rule30WesternReferences.Stripe.diagonal` by
`Rule30CenterRuns.black_triangle_evol` after shifting our centre to site −1. S47 already contains the
moving interval (private `Stripe.moving`) and both boundary values. Credit and call its public diagonal
in the kit. The verifier pin predates S47. The new step is the two-sided finite triangle giving a
bijection between the free readings and a centred patch for every history. Checked on `5193a04`
against 697 portal entries and 24 open PRs, including the wall bounds in #774 and exact returns in #779.

## P172 · 2026-12-21 · Exterior reports for the onset of a period build on R310, realization and the clock-entry criterion

- **Ours.** [M313](research/phase2/tensor/reports/README.md) and
  [S51 packet a](research/phase2/tensor/s51/README.md). Three cells beside the centre give one
  parity report per tick. Windows of p+1 reports for odd p and every row, one report for p = 1,
  and p+2 reports when the centre is not eventually white decide exactly when the centre enters
  period p. These lengths are optimal (`white_needed`, `sharp_even`, `sharp_odd`).
- **Known.** gptM5's R310 proves the single-seed version and gives the hand examples for
  sharpness. `Rule30Realization` builds the witnesses. `Rule30Prize.no_column_eventually_constant`
  gives the seed's two conditions. `Rule30ClockEntry.returns_iff_last_error` (R30-20261217-28e511)
  treats late western lag errors under an assumed centre period. Jen's theorem rules out two
  eventually periodic columns. Credit all of these.
- **Adjacent results.** `Rule30GateObserver` (R30-20261124-4eb126) detects entry into the gate trap
  from one column with least lengths. `Rule30TemporalPairs` (R30-20261129-9dff17) and #772 state
  different results. M306's nonreturn of the entrance word is internal.
- **Found by.** find_known on about 15 terms, the 697 portal entries, the 24 open kit PRs, kit main
  `5193a04` sources, and a literature search.
- **Record searched:** KIT, KIT-INDEX, PORTAL, both prior-art files, the ledger, R300–R313, R335 and
  M306, the portal list, the open kit PRs, kit sources and the web.

## P173 · 2026-12-21 · Exact black prefixes use the simultaneous wall time and the moving shield

- **Ours.** [R338](research/phase2/tensor/shortest/README.md) proves in Lean that agreement
  on all free suffixes detects every required moving boundary bit, hence gives the exact
  paired-radius minimum. The extremal mean and the one-row lower obstruction are related results.
- **Known.** P171, S47, S50 and M309 already give the shield, a sufficient prefix and the
  first four minima. `Rule30Realization.realize` supplies actual histories.
  `Rule30PulseRelay.nineBuilds` and `Rule30FiniteBlackRuns.runBlack_rowAt` give a finite test.
  The simultaneous wall problem H(k) and potential certificates are in
  [jangsa #746](https://github.com/WolframInstitute/Rule30PrizeKit/pull/746) and
  [#747](https://github.com/WolframInstitute/Rule30PrizeKit/pull/747). Harry Wade's
  [#774](https://github.com/WolframInstitute/Rule30PrizeKit/pull/774) improves the rate to
  ⌊(108k+61)/13⌋. Its [first revision](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ceea82cae888b716ba54f0f3137bce697c9d481/lean/Ruliology/CellularAutomata/Rule30WallPotential.lean#L553-L573)
  already has ten sharp times, later omitted at the maintainer's request. Wade's
  [#779](https://github.com/WolframInstitute/Rule30PrizeKit/pull/779) bounds exact returns by
  two ticks per pair. `Rule30CheckerboardLock.front_exact` builds on Trevor Cappallo's
  observations. `Rule30GateClocks.prefixExp_le_B`, `Rule30RecordCharge.B` and
  `Rule30BinaryLimits.limit_prefix` supply the return and compactness arguments.
- **Found by.** Record searched in the [plan](research/phase2/tensor/shortest/plan.md).
  In particular, inspect earlier PR revisions as well as the live text when searching for exact waits.
- **Credit.** Reuse the known waits and upper bound explicitly. R338 proves the converse
  needed to convert them into shortest forcing prefixes, including the eight-tick exception.
  Its finite partition refines #774 and independently checks the first twenty H values.
  We claim no priority for the individual waits.

## P174 · 2026-12-21 · The first relay already contains the seven-tick obstruction

- **Ours.** R338's `sevenRow` has black sites 1, 2 and 5 in its initial east. [R340, S52](research/phase2/tensor/s52/proposal/README.md)
  now calls the kit witness directly in the catalogue proof and credits it in the essay.
- **Known.** [`Rule30PulseRelay.exact_first_relay`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30PulseRelay.lean#L582-L602)
  uses the same initial east, integer 19, and proves site 2 white at tick eight. Taking nine black ticks
  and using `nineBuilds` shows that the required OR at tick seven is zero. The module's `relay`
  and `repeat_block` already use the credit of two ticks per pair for white endpoints.
- **Found by.** Inspection of the entire pulse relay source on `5193a04` for the S52 proposal.
  Searching for shortest prefixes alone misses the witness because it is phrased as an exact relay.
- **Credit.** The witness is known. The portal pin predates that module and checks it directly.
  R340 adds a converse for one-way forcing, a fixed obstructing target at each radius, and a
  necessary and sufficient test for arbitrary nondecreasing prefix budgets. See P171 and P173.

## P175 · 2026-12-21 · Vertical event words and right-diagonal returns

- **Ours.** [R343–344](research/phase2/population/events/README.md) classify the seed openings and give
  [the exact centre language](research/phase2/population/events/neighbours.md) under two active neighbours.
- **Known.** Kit `a1afb9a` [Rule30RightPeriods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean)
  already has right-diagonal monotonicity, power-of-two periods and the doubling law.
  [Rule30Realization.realize](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30Realization.lean#L127)
  supplies any chosen centre and strict initial east. Jen's cell and left edge are the seed definitions.
  R323–334 treat row events, countdowns and flips. R66–67 use other events.
- **Search.** Event word, births, adjacent zeros and isolated whites missed the connections.
  Right edge, right periods, realisation and the exact module names located them.
  The [standard seed prefix](https://mathworld.wolfram.com/Rule30.html) agrees with the direct calculation.
- **Credit.** The triangular period argument rederives a known mechanism. Here the first
  different depth is exactly the first different age on vertical columns. The five-phase
  condition and the two-sided word construction use realisation. No priority claim.

## P176 · 2026-12-21 · Sharp black prefixes after kit main a1afb9a

- **Ours.** [M315](research/phase2/tensor/deadlines/README.md) and
  [S52 packet a](research/phase2/tensor/s52/README.md). These carry gptM5's R340 module
  `Rule30SharpPrefix` unchanged: sharp, one-way and single-target thresholds for every radius.
  The new test is COMPUTED. Through m = 30 the last deadline H(m) − 2(m−1) always dominates,
  by at least four ticks. The general case is open.
- **Known since P173.** Kit main `a1afb9a` now carries #774's refined bound as
  `Rule30WallPotential.Refined.builds`, ⌊(108k+61)/13⌋, with `sharpSeven` (62 ≤ H 7) and the
  exact seven-pair wall. These lemmas are cited by name in the essay and the PR text.
  #746, #747 and #779 are closed. `Rule30WallReturn` and `Rule30WallLocking` concern exact
  returns and interfaces between periodic backgrounds. The kit has no least simultaneous wall
  time, so `H` here is new. Credit all of these, together with P173 and P174.
- **Found by.** The live portal list (698 entries), the ten open kit PRs, the commits from
  `5193a04` to `a1afb9a`, and the sources of `Rule30WallPotential`, `Rule30WallLocking` and
  `Rule30WallReturn`.
- **Record searched:** P171, P173–P175, KIT, KIT-INDEX, PORTAL, the ledger through R344, R338,
  R340 and the proposal files, kit main `a1afb9a`, the portal list and the open kit PRs.

## P177 · 2026-12-21 · First interruption and periodic strips

- **Ours.** [R346–348](research/phase2/population/events/breaks/README.md). Exact date
  and set of first empty sites among three, horizontal input distances, independent
  controls, the [word classification](research/phase2/population/events/breaks/words.md)
  and [explicit edge estimate](research/phase2/population/events/breaks/MixedGain.lean).
- **Record searched.** P175, the kit and index at a1afb9a, portal and both prior-art
  files, ledger and archives. Three active, empty event, first interruption, 11100,
  interruption, isolated whites, travelling pattern, five phases. Also checked the
  earlier portal and open-PR snapshot and searched for Rule 30 11100 travelling
  defects. No claim to priority. The phrase *first interruption* misses the kit
  connections. Search also for departure, temporal pairs and periodic strips.
- **Wave and local rules.** Lowry's [Rule30SpatialIsolates](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30SpatialIsolates.lean)
  and Molina's [Rule30NoIsolatedBlackFive](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30NoIsolatedBlackFive.lean)
  already use 11100. [Rule30EtherThreeDeparture](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30EtherThreeDeparture.lean)
  gives a related front calculation for a different ether. The alternating-centre
  flank mechanism is already in the kit. See S39 and
  [the pulse argument](research/phase2/tensor/jumps/proof.md). The ten-black
  interruption uses the kit's [nine_black](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean).
  P175 covers Jen and the realisation theorem.
- **Edge.** [MixedGain](research/phase2/population/events/breaks/MixedGain.lean)
  uses bair82's [period_predecessor_finite](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30VacuumGapAncestry.lean)
  and Kurtuluş's [edge_no_spatial_period_all](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30EdgeNoSpatialPeriod.lean).
  Molina's [no_periodic_strip](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30HorizontalVocabulary.lean)
  already excludes fixed-depth strips qualitatively.
  Herbert's [leftmost_masked_margin_log_three](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30DrivenLogWindow.lean#L88)
  applies with p = 5 on R344's interior C,E pair. It gives a stronger asymptotic
  saving of three times log₂ a up to an additive constant. For p = 5,
  [WireLog.base](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a/lean/Ruliology/CellularAutomata/Rule30Certificates/DrivenWireRate.lean#L264)
  has integer logarithm 12,307, so that particular theorem requires a ≥ 2¹²³⁰⁸.
  Credit the logarithmic saving as known. Here the mixed-period spatial exclusion
  gives useful explicit early thresholds.

## P178 · 2026-12-22 · Only the west can force the centre

- **Ours.** [M320](research/phase2/population/events/west/README.md). The west shadow beside a
  centre without 00 and the east's demands. An exact finite test for forbidden windows, complete
  for windows without two whites in a row. West certificates and the exact forcing criterion.
  All 16,000 minimal windows to length 22. Certificates at every seed tick to 1,048,174 and for
  every finite left half-row to width 22. The open left-half statement QW and its period-2
  consequence.
- **Record searched.** P177, the kit at main `2957f30` and its 10 open PRs, the live portal
  list (700 entries, titles, and abstracts of the closest entries), both prior-art files, the
  ledger and archives. West decides, shadow, demand, forbidden window, isolated white, 00-free,
  no two consecutive whites, centre interruption, left-finite, right half drops out, effective
  boundary, golden, GE2, nine black. No claim to priority for the shadow itself. It follows
  directly from the rule. We did not find the exact test, its completeness, the certificates or
  the computations.
- **Kit ingredients.** [Rule30Realization.realize](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2957f30/lean/Ruliology/CellularAutomata/Rule30Realization.lean) shows the east
  cannot force and gives completeness. [Rule30DrivenLeft](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2957f30/lean/Ruliology/CellularAutomata/Rule30DrivenLeft.lean) and
  [Rule30MaskedJen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2957f30/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean) drive the left half by the centre column. The shadow
  closes that loop while no interruption occurs.
  [Rule30PeriodTwo.golden](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2957f30/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean) is the window aBa under alternation.
  [nine_black](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2957f30/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean) gives B⁹a.
  [Rule30PeriodTwoWidth13](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2957f30/lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth13.lean) (GE2) and the windows are
  incomparable. Each excludes gap patterns the other allows.
- **Closest portal work.** Cappallo's walls (R30-20261130-86e642, R30-20261201-e9c200, kit
  Rule30NineBlackWall and its companions) remove the right half when every right half gives a
  fixed readout at white ticks. Here the readout is a demand that the east may fail. Mendoza's
  R30-20261216-361e99 bounds the centre words beside a fixed left half by 14^⌈T/8⌉. The shadow
  adds that at most one word of each length avoids 00. Kovačič's R30-20261026-e67465 turns finite
  death bounds into black windows on the zero-boundary left half. Cappallo's R30-20261217-28e511
  locates the last error of the western neighbour of a clock. Kurtuluş's Rule30RunTransitions
  and Lowry's Rule30SourceArrivals treat periodic singleton centres with isolated whites.

## P179 · 2026-12-22 · A centre break against every east

R349–350, gptM5. [Comparison and proof](research/phase2/population/events/choice/README.md).
Record searched in R243, R342–348, M320, P61, P175–178, the two prior-art files, the ledger,
KIT, KIT-INDEX and PORTAL. Terms included shadow, interruption, quiet, five phases, 225,
GE2, arbitrary east, almost every west, compactness, density and swap.

- R348 predicts one row's first empty sites. M320's `West` tests every eastern completion.
  The kit's `Rule30PeriodTwo.golden` supplies the sufficient obstruction aBa. R350's converse
  assumes that C belongs to the first three-site interruption. It constructs an east meeting
  either remaining long ending by a six-bit condition moving west one site per three ticks.
  `Rule30EasternPhases` at `b027a19` also uses +1 and the OR of +2,+3. It bounds five sampled
  counts under a repeated centre fall. Its hypotheses and conclusion differ from the two
  local transfer identities and the all-length converse.
- `Rule30Realization`, `Rule30LightCone` and `Rule30BinaryLimits` supply the tools for the
  fixed-east count and M320's proposed compactness argument. Fair initial western bits give
  fair centre bits for each fixed east. The [uniform estimates](research/phase2/population/events/choice/width.md)
  count the union over all easts, including choices depending on the western word.
- The 22-tick alternating improvement over GE2 amounts to the known 225 obstruction on
  two-sided streams. See [P61](#p61--2026-11-24--the-six-cell-onset-already-covers-the-event-bracket-on-ge2),
  `Rule30PeriodTwoExclusions.not_reads_225`, the six-site onset work, the October placego
  catalogue and the [existing growth calculation](research/k50_2/finite-left.md).
  [The 58-tick calculation](research/phase2/population/events/choice/gaps/proof.md) allows
  independent witnesses on overlapping windows. `Rule30UniformEntry` concerns one physical
  trajectory. Nersissian's `Rule30PeriodTwoSwapBlocks` admits arbitrary schedules under
  GE2FamilyWords. [R243](research/wheel/swap-choices.md) already rules out a common east
  for these schedules. The additional thresholds measure the window length required with
  unrelated easts. No priority claim.

## P180 · 2026-12-22 · Constant columns and uninterrupted triples

R351–352 · [Classification and comparison](research/phase2/tensor/onset/constant/README.md).
Kit `89a5cce`, 704 portal entries at 09:51 UTC. Searched the two prior-art files,
KIT, index, ledger, portal abstracts and headlines for constant traces, eventual
constancy, checkerboards, white rows, invasion, extinction, periodic ancestors,
11100, half-lines, and the six headline names. Compared the diffs and discussions
of #786, #785, #784, #632, #504 and #502. They concern automaticity, Walsh
scores, quadratic relations, diagonal carries and two white-window problems.

* [Condrey](https://arxiv.org/abs/2609.09431) solves the constant-from-launch
  fibres with a prescribed right half, sharp finite-prefix bounds and finite
  exclusion. `Rule30SharpConstantRuns` already treats the finite initial runs.
  `FiniteConfigs` supplies Jen for every leftmost-black start. The unrestricted
  arbitrary-onset criterion is our R302, reviewed M306. R335 did not adequately
  credit Molina's `Rule30AlternatingPreimageSync.black_tail_sync` and
  `white_tail_sync` for arbitrary onset. They now supply both inverse bounds.
  Invasion is Quint's `Rule30MultiStrainHealing`. Cappallo's
  `Rule30CheckerboardLock` and the three-step converse in `Rule30CheckerboardDynamics`
  concern the inverse front. [Sharp dates](research/phase2/tensor/onset/constant/cost.md)
  use those mechanisms and Herbert's `Rule30FrozenRuler` edge coordinates.
* The gap and strip implications are bair82's `Rule30VacuumGapAncestry`.
  Molina's `Rule30PeriodicRightPreimage.black_image_ancestry` and
  `Rule30PeriodicPreimageDepth.depth_cap_global` already give the period upper
  bound and the ring clock. `Rule30InverseSpatialPeriod` is Lowry's whole-line
  lift. Molina's `Rule30PreimagePeriodExact` has the local doubling criterion.
  Cappallo's `Rule30InversePhases` realises the 3·2^k phases on western tails
  of finite-seed inverse layers. The new classification concerns the **initial
  whole line**, number of eastern completions, and exact date at which an
  arbitrary edit bounded on the left gets a leftmost black. `Rule30TraceMerge`
  treats trace equality and eventual finite support. `Rule30ZeroMaskVacuumAncestry`
  and [82686b](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261122-82686b)
  concern a right-side mask or a zero-boundary tail. Neither supplies those
  completion quantifiers.
* The travelling 11100 wave is known. See `Rule30SuperluminalWaves` on shifting
  configurations and `Rule30NoIsolatedBlackFive` on horizontal avoidance of
  010. [Three](research/phase2/population/events/Three.lean) already has the
  five-date test on the next row. [R350](research/phase2/population/events/choice/README.md)
  uses a moving departure for a different task. Here the exact same-row
  threshold is 3m+18. Its infinite consequence requires a global wave on the
  next row. [The spectrum argument](research/phase2/tensor/onset/constant/periods.md)
  adapts the private onto proof from `Rule30ElementaryFactors` and uses
  `Rule30BinaryLimits`. The doubled-ring criterion concerns all nonconstant
  periodic targets. Check its independent novelty before any separate proposal.

**Chain test.** No matching all/one/none result found. The variable is a whole
eastern continuation at an arbitrary cut. No finite depth or width is being
advanced by one more certificate. This is a candidate review, without a claim
of priority or release approval.

## P181 · 2026-12-22 · How far east a change to a periodic row can hide

- **Ours (M322).** [Where the edge appears](research/phase2/tensor/s53/review/README.md). One tick moves the first
  difference from a row of spatial period p at most 2p sites east, whatever lies beyond it. After t ticks it lies between
  d−t and d+2pt. In S53 this bounds the place of the new left edge.
- **Known.**
  - Cappallo's `Rule30CheckerboardLock.pre_clean_left` is the case p = 2, four sites per step, for every predecessor.
    `front_exact` attains it over any number of ticks. `pre_agree_left` is the westward determination, used directly.
  - Our `Rule30HealingBound.front_ge` (R30-20261103-e660e4) bounds the western side from the background, more sharply.
    `Rule30DistinctionHorizons.western_distinction_horizon_refraction` says when the western extreme is attained.
  - `Rule30ErrorEdge` (`heal_iff` and the jump laws) treats the same moves for two arbitrary arrays, with no bound on a jump.
  - Lowry's `Rule30InverseSpatialPeriod` and `Rule30SpatialPeriodLifting` count the same four pairs to bound a
    predecessor's period. `Rule30ReusableWire` uses up to four periods to the east.
  - `Rule30EtherDefectTransport` (R30-20261129-27e27b) follows the first difference on one ether beside a driven wall.
- **Record searched.** Kit `89a5cce`: README rows and theorem statements for first and leftmost differences, 2p bounds,
  healing, fronts, predecessors and agreement to the left. The 704 portal entries at 11:13 UTC by title, abstract and
  headlines. KIT, KIT-INDEX, PORTAL, both prior-art files and the ledgers with find_known on first difference, leftmost
  difference, periodic background, hide, jump at most and leftmost black. "First difference" missed the checkerboard case.
  Reading the kit's lemmas on agreement to the left found it.
- **Credit.** The general period is new here as far as found. The method and the sharp case are Cappallo's and Lowry's.

## P182 · 2026-12-22 · One exterior across repeated observations

R354–355. [Research map](https://un1crom.github.io/rule30/rule30-research-map.html),
routes 1, 3 and 8. Checked the linked [bare wall](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)
and [safe invariant](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/safe-invariant/RESULTS.md)
at Condrey's comparison revision 3bf7ccfb, kit 89a5cce, portal snapshot,
both prior-art files and the ledgers. Terms included 0111, 112 ticks,
28 blocks, bare wall, fixed lag, 14179, pivot and alternating returns.

* Condrey gives the 20- and 32-cell components, 19 black observations outside
  A, the dominant five-hit rhythm, the lag-28 goal and seed 12002928. The map
  combines this with the singleton deadlines. Our [test](research/phase2/tensor/schedule/README.md)
  bounds time before entry and enumerates the admissible late entrances.
  [Quiet intervals](research/phase2/tensor/schedule/quiet.md) exhaust the 28-periodic possibilities
  on 128 samples in A and give costs for departures. The settling clock and
  paired reconstruction are Kit SeedLeftSide, Herbert et al. FourFronts and
  Cappallo EdgeLocation. The single-witness bound is their application.
* Nersissian's Rule30GateTrapBranching uses independent control at site 19.
  Our [access and return checks](research/phase2/tensor/schedule/branch_returns.md) retain a common east.
  The 98-tick Rule30PeriodTwoSwapBlocks question was already addressed in R243.
  Both concern prescribed alternation, distinct from 0111. No priority claim.

## P183 · 2026-12-22 · Quiet stretches, departures and failed windows

- **Ours.** R356, [S54 proposal](research/phase2/tensor/s54/proposal/README.md), extends P182 and R355.
  The 29 calendars have a sharp fourteen-sample identification length. One slip forces fourteen consecutive
  failed window starts, attained locally by a finite driven east. The single-seed deadline for these starts
  is proved in Lean from the 0111 hypothesis. The classification, group costs and four-slip deadline use
  explicit finite inputs. Four slips require one 1001. A 101 with 84 whites each side is excluded by both
  implementations even though every 28-sample factor occurs in the graph.
- **Known.** [Condrey, §§3–4](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)
  supplies the components, motif, experiment and eventual question. The [research map, 1](https://un1crom.github.io/rule30/rule30-research-map.html#wall)
  gives permanent entry and one disagreement per deadline. Kit `Rule30EdgeLocation.white_witness`,
  `Rule30FourFronts` and `Rule30SeedLeftSide.seed_eq_A0_from_F` give the clock used here.
  `Rule30GateTrapBranching.rightStep` supplies the update. `Rule30QuantitativeMaskedJen.defect_window`
  is the earlier lag bound. Period-four absorption, rotation and ether trap assertions concern different events.
- **Found by.** P182, kit 89a5cce, KIT, KIT-INDEX, PORTAL, both prior-art files, the ledgers, 704 portal
  records at 11:38 UTC, the changes and discussions for #786, #785, #784, #632, #504 and #502 at 11:51 UTC.
  Searched the proposed names, motif, quiet intervals, phase slips, bare wall, lag 28, 112 ticks and 14179.
  Searching white witnesses alone also finds earlier diagonal and gate bounds. None gives a count or
  classification of changes between two quiet patterns.
- **Credit.** The proposed extension is about complete stretches, arbitrary groups and the sharp obstruction
  at a slip. No chain found. The time constants alone are applications of earlier theorems. Question 3 of
  the [atlas note](ATLAS-EXTENSION.md) credits Nersissian’s separate families and replays the earlier R243
  swap result. It is outside S54.

## P184 · 2026-12-22 · First differences, exact places and first edges

- **Ours (M322, R357).** [S53 review](research/phase2/tensor/s53/release/README.md). Correction to P181.
  The 2p bound for one step is sound. Its application to the first edit is a short consequence of more
  general results already in the kit. The revision uses those results directly.
- **Known.** In [Rule30VacuumGapAncestry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30VacuumGapAncestry.lean#L183-L229),
  bair82's `period_predecessor_finite` uses Lowry's `period_predecessor_window` to recover doubled
  period at a cost of 2p on a periodic output with a white marker. Under image agreement through d+2p,
  a white among d−2, d−1, d suffices. In the remaining case `black_predecessor_period_three` gives
  equality to the bit at d−3 for each predecessor. See also `mixed_template_predecessor`. Cappallo's
  sharp example needs a final lock in `front_exact`. Prescribe one in a finite checkerboard perturbation
  and use `finite_perturbation_past` to supply arbitrary duration.
- **Further ingredients.** `black_slab_periodic_ancestry` gives the trim needed at the penultimate row.
  Molina's `Rule30AlternatingPreimageSync.scan` gives the inverse from two bits.
  Quint's `Rule30EntropicBorders.uniform_four_pow_lightcone_preimages` counts the finite fillings of
  a prescribed output word. See also `Rule30DeBruijnFlow`. The three-state action and gap congruence
  in the separate [sharp one-step argument](research/phase2/tensor/s53/release/advance/jump.md)
  already appear in `Rule30PreimagePeriodExact`, `Rule30InverseTreeSync`, `Rule30PreimagePeriodLift`
  and `Rule30PreimageResetLanguage`.
- **Found by.** A search for first differences and edges misses estimates stated as losses at the
  end of an interval. Search also on predecessor windows, white markers, periodic ancestry,
  inverse scans, finite cone preimages, first appearance and half-lines. Checked the sources at
  `89a5cce`, KIT and KIT-INDEX, prior-art files and ledgers, PORTAL and the 704 entries at 12:04 UTC,
  the six open changes and their discussions, and [Condrey](https://arxiv.org/abs/2609.09431).
- **Credit.** Treat the 2p loss as known. The catalogue search found no equivalent of the fixed-west
  classification with arbitrary transient, the exact position test from 2t+1 bits given extinction,
  or the 3·4^(t−1) count of initial half-lines with a specified *first* edge. The factor four is
  ordinary left inversion. The new restriction removes the one immediate parent with an earlier edge.
  See P180 for the classification's ingredients. No chain of parameter instances.

## P185 · 2026-12-22 · One edge, one trajectory

- **Ours (M323, R358).** S53's [inverse count](research/phase2/tensor/s53/final/README.md)
  counts initial western half-lines giving a specified first leftmost black cell.
- **Known.** [Rule30TraceEdge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30TraceEdge.lean#L28-L39)
  supplies `HasLeftEdge`, `hasLeftEdge_evol` and [`hasLeftEdge_unique`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30TraceEdge.lean#L95-L102).
  These are unconditional on both the pin and main. The nearby open observability hypothesis is separate.
- **Found by.** M323 searched for the underlying edge predicate and propagation lemmas. Searches for
  the first appearance or the count alone miss them. R358 verified direct substitution in both Lean forms.
- **Credit.** Edge persistence and uniqueness are known. Packet b imports them and removes R357's duplicates.
  The new count distinguishes first arrival anywhere from having an edge at the chosen date. See P184.

## P186 · 2026-12-22 · A lag window at site 1 for the single seed, and what the A graph already forbids

- **Ours (M325).** [S54 packet a](research/phase2/tensor/s54/README.md) and its [carrying read](research/phase2/tensor/s54/review/README.md).
  `one` gives a slip with first tick in [u, 2u−87724] for lag 112 under the 0111 tail. The read also finds that 805
  of the 810 excluded departures contain a word unreadable inside A, `11` among them.
- **Known.** Molina's [Rule30LagDiscrepancy](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30LagDiscrepancy.lean)
  `singleton_window` (kit, 16 December) gives, for any lag p and centre agreement through 2u+p, a white tick before
  2u+p where site 1 differs. `one` sharpens the end to 2u−87724 at p = 112 using the settled diagonals, and is an
  application of `Rule30EdgeLocation.white_witness`. P183 cited only `defect_window`. The 27-cell set of prefixes
  that never leave A is the kit's 0111 ether lock (`Rule30PeriodFourLockTower`, width 13+7d at d = 2). The forbidden
  words are properties of Condrey's graph, and the method is the standard subset construction.
- **Record searched.** Kit `89a5cce` for slips, lag windows, `white_witness` users, `tally`, `window`, `Good`, `Tail`,
  lag discrepancy, ether locks and fronts (`Rule30EtherThreeErosion`, `Rule30EtherThreeDeparture`, `Rule30MovingWall`,
  `Rule30TruncatedEtherFront`, `Rule30EtherEpisode`). The live portal list at 14:05 UTC (705 entries) for 0111, phase
  slips, quiet stretches, Condrey, bare wall, lag 28, 112 ticks and 1001. The seven open PRs. P182–P185.
- **Credit.** The lag window at site 1 is Molina's. S54's `one` is a sharper instance at one lag, and its module now names
  `singleton_window`. No chain.

## P187 · 2026-12-22 · Four slips attained, shortest breaks and simultaneous period failures

- **Ours.** R359 [S54 review](research/phase2/tensor/s54/release/README.md), extending P183 and P186.
  A whole family of finite driven rows stays in A and realizes just two black samples, 128 and 131.
  The sharp local break has only two forms and six prescribed slips. The single-seed hypothesis for detection
  can be restricted to a finite interval. Separately, [all short periods](research/phase2/tensor/s54/release/variable/README.md)
  fail across a run of adjacent short windows on the observed pair, even with the period changing by window.
- **Known.** Condrey's component and motif, Nersissian's right step, the period-four tower's prefix transfer and
  white lock, and the single-lag discrepancy results precede this. The lock at width 27 is a mechanism already
  known. What is added is a trajectory entering it after precisely the required long bracket, with paths proving
  membership for every sample. The discrepancy theorem in P186 is `Rule30LagDiscrepancy.Window.singleton_window`.
  `Rule30EdgeLocation.white_witness` and `repeat_bound` supply the clock arguments. The variable-period lemma uses
  the familiar Fine–Wilf overlap principle. Its sharp width concerns the abstract inference on binary streams.
- **Record searched.** P182–186, `find_known.py` on the claim names, prefix transfer, overlap, packing, lag witnesses
  and least period, kit `89a5cce` including `Rule30PeriodFourLockTower`, `Rule30LagDiscrepancy`, `Rule30EdgeLocation`,
  `Rule30RepeatRecurrence`, `Rule30DyadicSeparation`, `Rule30MaskedPacking`, `Rule30DrivenWindow` and
  `Rule30DrivenLogWindow`. Portal list of 705 at 14:46 UTC, seven open PRs and discussions at 14:53 UTC.
  Found fixed-lag, recurrence and packing results. No matching short-break classification, four-slip construction
  or simultaneous consecutive-start statement found in this record. No claim of priority outside this search.

## P188 · 2026-12-22 · Whose results S54 builds on: Foltz-Smith's question and Condrey's wall

- **Ours (M326).** [S54](research/phase2/tensor/s54/README.md) builds on these. They correct
  P182, P183, P186 and P187. [The facts are checked](research/phase2/tensor/s54/review/credit/provenance.py).
- **Known, from Russell Foltz-Smith (un1crom).** The [research map, question 1](https://un1crom.github.io/rule30/rule30-research-map.html#wall)
  asks S54's question. It sets a [fixed-lag deadline](https://un1crom.github.io/rule30/rule30-repeat-deadline.html), which
  forces a slip on the single seed in every late window, against Condrey's component A, and bounds in terms of T when
  the east stays in A. It suggests keeping one exterior across successive blocks, which is what every S54 exclusion does.
- **Known, from David L. Condrey** (`dcondrey/rule30` at 3bf7ccfb).
  - [The bare wall at 0111](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md): the four-tick graph, A, at most 19 black samples outside it
    (`r30-bw-component-reduction`), the five-hit word and 12002928 (`r30-bw-a-stay-lemma-open`), and the phase slip
    b(k+28) XOR b(k) with the target of finitely many slips (`r30-bw-phase-slip-target`).
  - No two consecutive samples are black, for **any** row (`r30-bw-trigger-first-return`). P186 and M325 listed `11`
    among our findings. That was wrong.
  - [Safe invariants](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/safe-invariant/RESULTS.md): a closed white set of prefixes certifies white for good
    (`r30-si-entry-safety-split`), and the family C_m at width 13+7m (`r30-si-0111-pumped-family-closed-all-m`). The 27
    prefixes in `four_attained` are C_2, 26 prefixes at width 27, with the entry prefix 107551026. P186 and P187 named
    only the kit's tower for this lock. The kit's `Rule30Ether.wallStates` at the white phase of 0111 is C_0 with one
    further state, 4004, as the research map records.
  - Condrey's files credit the slip target and the family C_m to external notes of 2 and 3 October, without naming
    their author, and check both independently.
- **Found by.** The owner pointed out that S54 rests on the map and on Condrey. Searching for our theorem names
  misses all of this, since the overlap is in definitions and in the question. Read the sources a result starts from
  for definitions, targets and suggested tests.
- **Record searched.** The research map, its text guide, structured data and bibliography, and the pages on repeat deadlines, locks at
  the wall and the shared gate (whose phase slip is between neighbouring clocks, a different quantity). Condrey's two result files,
  citation file and all 2,766 records at 3bf7ccfb, still that repository's main at 15:29 UTC. Kit `89a5cce`, `Rule30Ether` and
  `Rule30PeriodFourLockTower`. The portal list (705 entries) and seven open PRs at 15:29 UTC.
- **Credit.** Foltz-Smith signs portal entries as "Russell Foltz-Smith (un1crom)". Condrey asks for the paper
  arXiv:2609.09431 and, for a single claim, its record id and commit. Documents and data there are CC BY 4.0. Neither
  author's pages state joint authorship of the map, which says that Condrey's Proof Atlas inspired it.

## P189 · 2026-12-22 · The two 27-prefix sets in S54

- **Correction.** P188 gives Condrey’s C₂ with 26 members and the extra prefix in S54. The original packet C
  essay also identified the resulting 27-prefix set with the kit’s tower. At the white 0111 phase the depth-2
  tower adds 65607986, whereas S54 adds 107551026. Their intersection is C₂ and their one-block images both
  equal C₂. [Lean comparison](research/phase2/tensor/s54/final/Compare.lean) at `89a5cce` and
  [direct construction](research/phase2/tensor/s54/final/checks/provenance.txt). The reviewed copy corrects that
  one sentence. The lock mechanism and phase-slip question remain credited as in P188.
- **Record searched.** The map, fixed-lag page, Condrey’s wall and safe-invariant files at `3bf7ccfb`,
  `Rule30Ether.wallStates`, `Rule30PeriodFourLockTower.InEtherWallP4`, lag windows, moving-edge and front
  results, P183 and P186–188, the 705-entry portal list and seven open PRs with changes and discussions at
  15:58 UTC. No new portal or PR overlap and no chain. The nine kit claims address arbitrary bit streams,
  positive lags and finite intervals. The classification with extra graph inputs stays in the portal essay.

## P190 · 2026-12-22 · Calendar switches and the actual driven limit

- **Known.** P183 and P186–189. [Foltz-Smith](https://un1crom.github.io/rule30/rule30-research-map.html#wall)
  asks the scheduling question. [Condrey](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)
  gives the wall, phases and component. [S54](https://github.com/WolframInstitute/Rule30PrizeKit/pull/788)
  already recognises its 29 calendars and classifies both shortest joins at width 28. A lag deadline comes
  from Cappallo’s Rule30EdgeLocation. Pairwise [pattern correlations](https://doi.org/10.1016/0097-3165(81)90005-4)
  and identification from overlapping samples are prior mathematics.
- **Proposed in R361.** [S55](research/phase2/tensor/s55/proposal/README.md) locates every internal slip
  across an optimal switch for arbitrary dictionaries with a common period, constructs all ambiguous
  joins and transfers a single exclusion to all larger widths. Four matching starts, fourteen failures,
  four more matches occur on an actual driven east. A fifth preceding match is impossible. In A the
  limit is two. The exclusions have [separate finite proofs](research/phase2/tensor/s55/proposal/physical/README.md).
- **Search and chain.** Kit 9673e6d, portal 706 at 16:12 UTC, seven open PRs with changes and discussion,
  catalogue, index, prior records, headline names and literature in the proposal. Rule30WesternPeriodTwo
  constrains fall parities. Rule30ForcingSets tests spatial windows. Neither gives this switch law.
  The width-31 example alone would be an instance. The theorem supplies every width without a new search.

## P191 · 2026-12-22 · Overlap, early returns and simultaneous period failures

- **Known.** [Fine–Wilf](https://doi.org/10.1090/S0002-9939-1965-0174934-9) and the standard
  [overlap bound for runs](https://doi.org/10.4230/LIPIcs.STACS.2026.36) explain why nearby short periods
  agree. Cappallo’s Rule30EdgeLocation and Mamaladze’s Rule30MaskedRepeatLags bound repeats. BigOtis’s
  [joint_early](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30Orbit/Returns.lean#L826)
  already supplies an unbounded additive saving against an early joint repeat. It is inside the
  Rule30Orbit directory and absent from the headline list. Reindexing that result is an application.
- **Proposed in R362.** [S56](research/phase2/tensor/s56/proposal/README.md) extends the separate R359
  candidate in P187. One common interval of mismatches yields L consecutive starts all rejecting
  every period through Q. Width and the clipped deadline have separate sharp binary examples. For the
  singleton observation the first start is at most 2a+L. The opening 22022 prevents saving a tick or
  a letter uniformly. The extra kit proof transfers any fixed repeat saving to simultaneous runs and
  to eastern sampling on a finite clock of any positive stride.
- **Search and chain.** Same snapshot as P190. Reread the lag and factor results in P187 and the kit source
  beyond the index. Rule30QuantitativeMaskedJen supplies a mismatch for each prescribed lag under a periodic
  centre. Rule30LagDiscrepancy packs eastern differences. Rule30MaskedPacking counts factors. S54 and S55
  use one common period. No chain of simultaneous consecutive-window assertions found. Numerical savings
  alone would be instances. No claim of priority for the underlying string overlap lemma.

## P192 · 2026-12-22 · Lead of one, alternating spacing and five expanding rows

- **R363–365.** [Census and proof record](research/phase2/population/spacing/README.md). MEASURED for the
  distributions, western strip comparison and ordered displacements. COMPUTED in Lean for the signed
  equal-pair rule, crop and balance laws, displacement counts, two logarithmic lower bounds,
  five expanding rows and prefix areas. PROOF-SKETCH for the optimal swap cost at fixed gain and
  the uniqueness of the alternating reference. These last two include words outside the seed orbit.
- **Known inputs.** P167, R323–326 and S45 already give the update by runs. OEIS A070952, A246023,
  A246024, A246025, A246026 and A246597 agree on all supplied checks, including the final population.
  Ordered matching on a line, alternating phase switches and telescoping potentials are standard.
  The number of mismatches and the minimum number of adjacent swaps measure different things.
- **Kit at 9673e6d.** Rule30CheckerboardNormalForm has the fixed checkerboard defect gauge.
  Rule30CheckerboardLock already reverses four alternating cells in back_clean and pre_clean_cell
  and credits Trevor Cappallo. Apply the local step towards the moving west boundary for the
  spacing bounds. Rule30RowRunParity covers the parity of the population update.
  Rule30FiveColumnBound controls five fixed adjacent columns for T ticks. The five-row calculation
  here scans across varying widths, with an additional two-sided score for alternating spacing.
  Also checked the related edge staircases and cone packing. No priority claim or submission.

## P193 · 2026-12-22 · Reflection of the walk and the fair-row memory of the population

- **M330–332.** [Answer, results and proofs](research/phase2/population/displacements/README.md). COMPUTED in Lean for the flip law, the
  reflection of the walk, the displacement updates, the two-tick transport and the seed's population law. COMPUTED
  by exhaustive enumeration for c(k) to k = 19, with a second program to k = 9. MEASURED for the seed beyond its
  32-periodic strip against c(k), and for where the triangle's deficit sits. PROOF-SKETCH for the fair-row
  autocorrelation and for the absence of an exact local reversal.
- **Known inputs.** R365 supplies the walk, the displacements and their duality. R363–365 supply the census and
  population laws that `seed` restates. The mean-field density map is classical and was generalised by H. Gutowitz,
  J. Victor and B. Knight, Physica D 28 (1987). B. Martin, J. Cellular Automata 3 (2008): no nonlinear elementary
  rule is correlation immune. B. Hellouin de Menibus, V. Salo and I. Törmä, arXiv:2504.06058, compare
  symbol-frequency correlations of surjective automata with the identity. They give no response constant and do
  not treat Rule 30. We found no record of the values of c(k).
- **Kit at 9673e6d.** Rule30WalshFourier: every nonzero apex Walsh coefficient uses the western corner, which is
  why only the corner correlates with the apex. Rule30NullStokesAndTwins: an identity for the cross-correlation of
  column −L with the centre L ticks later; c(k) is the fair-row value of such a null-lag product.
  Rule30IterateConservation: every integer additive quantity conserved by an iterate is a constant plus a
  coboundary, which gives the remark on exact reversal. Rule30BiasContraction: biased inputs contract the centre
  bias. Rule30UniversalLeftSide and Rule30FourLeftSides describe the western strip. No priority claim or submission.

## P194 · 2026-12-22 · Attaining half, jumping over it and keeping it

- **[R366–369](research/phase2/half/README.md).** COMPUTED. Exact returns on R307 and R364, three integer
  carry statements and the 16-site pair in Lean, plus independent cycle checks. PROOF-SKETCH for
  the full threshold, single-cut characterisation, one-step Mellin formula and sharp ring bound.
- **Project and kit.** P167 and Census give the directional birth pairing. Rule30RightPeriods
  rows_at_powers_of_two and half_black give the arbitrarily wide two-row rectangles and diagonal
  windows. P192 and P193 supply spacing and fair-input dynamics. R369 reads M332 against
  Rule30WalshFourier and Rule30IterateConservation, spelling out the overlap term and the finite
  vacuum consequence. Prior Mahler coordinates and the pure-tripling comparison describe other
  samplings. The earlier RH transfer note asks about a proof on the centre orbit. An integral over
  all positive scales allows no such transfer by itself.
- **Outside.** See [references at the arguments](research/phase2/half/README.md). Mahler 1968 for
  one survivor at most per unit interval, Balazard and Saias on fractional parts, Bober on
  unshifted floor sums, Schneider and Schneider on digit sums, Grimm and Baake on homometry.
  The count of unlike pairs, the half-turn and finite fair-coin simulation are standard tools.
  The present examples concern loss of pair information under Rule 30. No priority claim.
- **Record searched.** R366, additionally homometry, pair correlations, two-point counts, Mellin,
  Hurwitz, factorials, Sparre Andersen and percolation. Kit at 9673e6d. No submission step.

## P195 · 2026-12-22 · Equality of the entire Rule 30 tally

- **[R370–372](research/phase2/half/tally/README.md).** COMPUTED. Criterion on even ticks in
  Lean, count through 2²⁴ and a further 785 exclusions. Exact sharpness for a checkpoint
  retaining the last population and western prefix while allowing rearrangement. PROOF-SKETCH
  for arbitrary finite lists of signed margins with variable initial width.
- **Known.** P167, P192–194, OEIS [A070952](https://oeis.org/A070952) and
  [A110267](https://oeis.org/A110267). The paired formula sums Rule30Spacing.seed.
  FiveRows supplies the earlier whole-row estimate. The free suffix needs different
  boundary conditions. The kit's Rule30BerlekampMassey concerns binary complexity of
  the centre. Our Hankel test uses integer populations. Rule30UniversalLeftSide and
  Rule30FourLeftSides give the context for the periodic west.
- **Outside.** The owner's substitution is Berstel's recurrence shifted by two,
  known, reproved here using [Beukers, Theorem 1](https://numdam.org/item/CM_1991__77_2_165_0.pdf#page=2).
  [Sutherland's December verification](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/index.html#skolemproblemproved)
  concerns a supplied recurrence. It does not supply one for a cellular automaton.
- **Found by** the owner's quotation, primary texts, R370 record search, OEIS and
  the kit at 9673e6d. Searches on accumulated population and row counts did not
  identify the substitution. Its characteristic polynomial gives the match. No priority claim.

## P196 · 2026-12-23 · The period-32 fork, the period-64 phase and their settling dates

- **Ours.** R375–378 use settled labels to count population. The six early doubling
  locations and the two deep labels are prior results. The cycle recurrence is known,
  reproved here to explain the scan. No claim to have computed the late transient.
- **Known.** P9–10 and P12 cover the criterion, inversion and earlier references.
  [Cappallo v2, Lemma 1, Theorem 2 and Corollary 3](https://hexagonmath.org/pdf/2612.00525v2#page=3)
  reports the single founder's choice 6cbda353 at wheel 1,420,878,969 and the phase
  b6e14797491eb868 at 2,107,985,255 with settling times 1,877,349,410 and
  2,785,259,785 respectively. This goes beyond the lower bound in P9. The preprint
  credits prior recursion work, including Berzai, and describes a separate check
  in progress. Our sign bounds to 2.56 billion rows allow either branch at the fork.
- **Found by** searching the exact depth with and without commas, the author and the
  paper identifier. The old internal entries on population and doubling did not
  identify this update. Credit the paper for the new input data and P9–12 for the
  underlying structure. No priority claim for the population analysis.
- **R445 follow-up.** The [column study](research/phase2/half/qwest/README.md) also uses Cappallo's
  [sampled front log](https://hexagonmath.org/api/v1/works/2612.00525v2/source?path=anc%2Fgpu_main.log)
  for bounds on whole histories. Its independent checkpoint check stops before the deep fork.

## P197 · 2026-12-23 · How the empty-event record identifies earlier rows

- **Ours.** [R380–384](research/phase2/half/ancestry/README.md) test population-preserving
  repairs of a genuine miss, reconstruct a finite history from three consecutive
  spatial maps of empty events, and bound what the scalar weighted counts decide.
  The western observation tests R375–378 and takes its prediction from P196.
- **Known.** P5, P115 and kit 22e8f1f cover the inverse direction, including
  Rule30Realization, Rule30PreimageResetLanguage, Rule30InverseTreeSync and
  Rule30WallRecordAncestry. Credit Jen for the adjacent-column obstruction
  (Rule30Jen). P167, S45 and the [row census](research/phase2/population/README.md)
  give the three-run formula and the two kinds of emptiness. P177 and
  [three active columns](research/phase2/population/events/neighbours.md) use
  the 11100 wave. P195, [R370](research/phase2/half/tally/programmability.md)
  and [R374](research/phase2/half/watch/ancestry.md) supply the ring insertions,
  seed-pair comparison, tally and rapid recovery example.
- **Found by** searching the record for ancestry, reverse damage, empty mask,
  interruption, empty event, 000, 101, three active, charge, 3R − 2H, population
  and the earlier forecast. The known input is the inversion, census and wave
  structure. No external priority or submission claim for the extensions.

## P198 · 2026-12-23 · The shared multiplier, authenticating an update and the western integral

- **Ours.** [R385–390](research/phase2/half/thirds/README.md) eliminate the
  adjacent-pair count in the weighted row identity. The resulting multiplier
  is −3/2 exactly at 1 and −2. Two checks with signed bases, or one ternary
  check, authenticate a proposed transition with its empty tags. False first
  ties show limits of aggregated observations. The extended western integral,
  position effect and correlation measurement are conditional on the inputs
  and assumptions described there.
- **Known.** R200, S45 and [the damage calculation §4](research/phase2/representation/damage-pyramid/README.md)
  already contain the moving-edge tripling and its change of origin.
  P167 and R384 give the counts and weighted emptiness, P195 and P197
  the earlier tally and ancestry tests. P196 credits the western rule and
  [Cappallo's two phase inputs](https://hexagonmath.org/pdf/2612.00525v2#page=3).
  R375 gives the integrated forecast. P166, R319 and P193, especially
  [M332](research/phase2/population/displacements/README.md), supply the
  independent-row comparison and the 19 exact correlations.
- **Found by** searching the record for tripling, negabinary, fixed frame,
  −3/2, empty charge, crossover, settled contribution, population,
  square-root, displacement, same foot and the two reported western forks.
  The local recurrence is reused. No assertion of priority, reproduction
  of the late settling times or proof of an all-time density.

## P199 · 2026-12-23 · The adjacent pair and the eastern extensions of a finite seed

- **Ours.** [R394–395](research/phase2/half/double/README.md) count the ordinary
  signed row population and its accumulated sum under the known edge extension.
  Census transfer, direct first ties from the children and a Lean check for
  matched intervals. No priority claim for the spatial or population identities.
- **Known.** Kit 22e8f1f. TransformsSeeds.evol_stripeSeed gives the entire
  picture from 1, 11, 101 and the longer stripe seeds. Rule30LiftedSaturation
  (Cappallo) supplies orbit_testBit_one and the append. Rule30AppendPairDensity
  (Nersissian after Cappallo) supplies append_orbit_bits, Chain and the
  analogous counting law for adjacent black pairs. Rule30CheckerboardNormalForm
  (bair82) covers the commuting padding and its classification. See P115–116
  and the earlier damage readout for interior agreement.
- **Found by** checking the ledger, prior art and catalogue for adjacent seeds,
  two adjacent black, stripe seed, append chains, checkerboard and eastern tip.
  Read the actual definitions and proofs in the local kit.

## P200 · 2026-12-23 · The integer formulation and a three-row linear test

- **Ours.** R370–372 give the accumulated tally and R395 the reduction
  for 11. R397 [reviews and extends](research/phase2/half/dual/README.md)
  a test suggested by the owner's Gemini report.
- **Known.** Gemini, *Coincidence in Recursively Generated Integer
  Sequences*, complete supplied Markdown, §§2–3 and 5. Source digest in
  [checks](research/phase2/half/dual/checks.md). The report independently
  recovered Rule 30 and the gap identity. It supplied the odd-pair
  elimination, two restart examples and a rank comparison using 92
  features over four fields. The finite examples do not establish
  divisibility at all powers.
- **Found by** reading the supplied file. Local searches for subword,
  dual odd, rank 22 and coprime minors missed this external work. The
  local tally and earlier finite controls appear under 0000, 1001 and
  programmability. See P195, P197 and P199.
- **Credit.** Gemini for the question about local linear identities and
  the odd-index reformulation. R397 adds the integer certificate with
  the cumulative score and quadratic time, the checked restart formulas
  and the paired extensions. No claim of literature priority.

## P201 · 2026-12-23 · Separating the two gap counts in Gemini Part II

- **Ours.** R399 [five tests](research/phase2/half/recheck/README.md)
  and [three regions at the crossings](research/phase2/half/recheck/audit.md).
- **Known.** The owner's Gemini Part II, §§2–4, digest in the audit,
  extends P200's calculation to a quartic and restates the periodic
  reset and alternating founders. P196, R375–378 and R385 give the
  earlier western projection. P199 and kit 22e8f1f give the append law
  and the checkerboard normal form. R370 gives finite imitation by wide
  founders, and R397 compares the two gap counts after an extension.
- **Found by** reading Part II and checking the kit, prior art and
  ledger under constant offset, same imbalance, checkerboard padding,
  settled width, moving cut and both four-letter words. The word
  isodiscrepant alone misses the existing append results.
- **Credit.** Gemini for posing uniqueness from the signed totals and
  the quartic check. R399 supplies the five-test recognition theorem,
  bounded-gap reduction, phase-by-phase certificates and signed split.
  No claim of priority beyond the internal comparison.

## P202 · 2026-12-23 · Paired differences behind a permanently white diagonal

- **Ours.** R400–402. KERNEL CHECKED first arrival, odd-site readout
  and comparison parity. COMPUTED graph thresholds on the band of
  western discrepancies. PROOF-SKETCH for the implications to finite
  founders and the bound on the width-22 episode.
- **Known.** Rule30LeftReset and Rule30LeftCoincidence, especially
  `closed_form`, `coincidence_iff` and `evwhite_iff_eventually_eq`.
  CL749 in PRIOR-ART-ARCHIVE.md records Berzai's Theorem 6.1 for the
  branch law including late discrepancies. Rule30FirstLossBounds
  uses `backCol_eq_strip`, odd-site reconstruction and a paired
  graph for *clock translates* with a white separation at most 22.
  R170–178 use the closing source. Rule30EveryKCascade, the every-k
  schedule, and the R178 joint scan underlie the inverse construction.
  The reference strip through 53,207 is Rule30UniversalLeftSide.
  The later position is compared with
  [Cappallo, §2](https://hexagonmath.org/pdf/2612.00525v2#page=3).
- **Found by** searching reset, branch, white fork, paired traces and
  triangular reconstruction, then tracing the kit's white-gap theorem
  and checking the output clauses. The term paired discrepancy by
  itself missed both the earlier source formula and the graph.
- **Credit.** The reset sum and triangular inverse are known, reproduced
  here. Gemini's Part IV focused attention on the last pulse. Our
  comparison uses two freely chosen histories with an identical
  western exterior and a common white gate. The agreeing boundary
  pair, exit parities, exact observation radii and the ten-cycle
  are the subjects of the [present calculation](research/phase2/half/paired/proof.md).
  No external priority claim.

## P203 · 2026-12-23 · Selection from the front of a settled western strip

- **Ours.** R403–404. KERNEL CHECKED. Once settled through f−4, one
  error at f−3 determines the next wheel from a run parity even when
  all four nearer bits are unspecified. PROOF-SKETCH and COMPUTED
  counts under uniform phase and suffix choices.
- **Known.** P202 covers the earlier last-reset formula and the
  inverse rule. Gemini, *Coincidence in Recursively Generated Integer
  Sequences*, Part IV §4 Theorem 15(2) counts equal values of the
  child along the support of the twin wheel. Part V Theorems 16–17
  give the corrected last-reset formula. Its §4 gives the 569-class
  period-16 calculation with one representative per rotation class.
- **Found by** the owner's supplied reports and the searches
  [in the plan](research/phase2/half/paired/choice/plan.md).
  Neither “extinction phase” nor “lower popcount” located P202.
- **Credit.** The last-reset formula is known. Reproduced the wider
  canonical counts and extended them to all phases. The three
  [selection tests](research/phase2/half/paired/choice/proof.md)
  use the current row with a settled prefix. The probability formulas
  concern an explicitly specified different experiment. No priority claim.

## P204 · 2026-12-23 · Jacobsthal founders and common divisors

- **Ours.** R405–406. [Recurrence across founders, spacing and the
  power of two in the signed triple](research/phase2/half/jacobsthal/README.md)
  KERNEL CHECKED. [Prime test and western exclusions](research/phase2/half/jacobsthal/divisibility.md)
  PROOF-SKETCH with COMPUTED checks.
- **Known.** The owner identified the five-test list with
  [OEIS A001045](https://oeis.org/A001045). See also
  [prime terms A049883](https://oeis.org/A049883) and
  [Wagstaff primes](https://mathworld.wolfram.com/WagstaffPrime.html).
  P199, P201, Rule30LiftedSaturation and Rule30AppendPairDensity
  supply the stripe and extension results. Rule30CheckerboardNormalForm
  has nat_normal_form_unique and collarDepth_Phi.
  Rule30CarryClustersAndDualTowerQ01 uses the signed triple and
  9x²−1 for the *zero-boundary* evolution, including
  dual_tower_minus_third_even_death, dual_stripe_s2k_period4_death
  and dual_tower_9x2_minus_1_odd_death.
- **Found by** the [searches](research/phase2/half/jacobsthal/plan.md)
  under padding, stripes and depth. The number sequence names alone
  missed relevant kit results.
- **Credit.** The append law and preserved depth are known. Apply
  them to whole rows and use elementary divisibility and roots of
  unity over a prime field. No external priority claim.

## P205 · 2026-12-23 · Reaching a white run from the settled edge

- **Known.** Antipov’s [PR 504](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504)
  and R30-20261201-3d4388 already transfer a common eventual clock
  to every-column white-run bounds, including a 28/5 logarithmic
  subtraction. The earlier Rule30WhiteRunLogMargin gives 6/5.
  Dyer et al. give the basic column bound. Benboubakeur et al.
  give the front walk for the white-wall half-line. The kit’s
  white_run_bound_single_pair with seed_white_black_176968 and
  seed_D87868_early already yields L+87,864 ≤ a from 177,578.
- **Found by** [R407–R409](research/phase2/half/paired/front/proposal.md)
  under first loss, reach, barrier, reset, clocks and age. The
  initial 23/5 target was weaker than the open PR.
- **Credit.** The gap checks at 24 and 26 are Antipov’s. R409 uses
  the earlier reset and location lemmas on two parts of the same
  row with black witnesses at different dates. The pair transfer
  works at every k independently of the colours or the next wheel.

## P206 · 2026-12-23 · Jumps of the first disagreement

- **Known.** Herbert et al., Rule30ErrorEdge, on agreement, healing
  and consequences of jumps through length seven. The three inverse
  classes and reset runs occur in Rule30PreimagePeriodExact and
  Rule30PreimageResetLanguage. See also M38 and the S53 jump note.
- **Found by** [R408](research/phase2/half/paired/jumps/README.md)
  under jump, predecessor, heal and reset. The new tests here fix a
  reference row and allow any jump length. The three possible prior
  positions refer to a specified endpoint. No priority claim.

## P207 · 2026-12-24 · Shared intermediate steps in clock bounds

- **Known.** Antipov's [PR 504](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504)
  also gives pred_white (the white predecessor), recurrent_copy
  (the coherent recurrent strip) and gap_ge28. Its private rewind
  transfers eventual periods on a cycle back to zero. PR 502 has
  pred_white too. Rule30VacuumGapAncestry.white_predecessor is the
  related physical-coordinate result in the kit.
- **Found by** [R411](research/phase2/tensor/s57/release/README.md)
  comparing proofs and hypotheses in the open patches after P205.
  Reuse any public versions merged before S57 goes to the kit. The
  independent contribution is the two-date transfer at a given pair.

## P208 · 2026-12-24 · Black-run first-loss split, periodic ether carry, and slope-14 driven masked windows

- **Ours.** E2 ([S58 proposal](research/phase2/tensor/s58/proposal/README.md)), KERNEL CHECKED in core Lean (14 headlines on kit `ef77d0f` and verifier pin `5fb5915`, plus 6 period-three trap headlines on kit `ef77d0f`). Splitting $4p$ wheels east of any $p$-periodic western prefix ($p \ge 1$) via `prefix_or_anchor` eliminates the $+4p$ backward-erosion penalty in `locate`, giving $5L + 3k \le 3m + 16$ (`black_run_of_prefix`, `black_run_of_return`, `black_forced_disagreement`) and $5L + 42\lfloor\log_2 a\rfloor + 262,916 \le 3m$ across every left-bounded row (`every_column_black`, `seed_black_log`). Carrying a dated pair across arbitrary spatial period $q \ge 1$ (`tile_stop`) and verifying 6-tick and 4-tick universal diagonal black hits on `Rule30Ether` ($7 \times 4$) and `Rule30EtherThree` ($12 \times 3$) subtracts $14\lfloor\log_2 T\rfloor + 87,606$ or more from coupled `0011`, `011` and `001` entry horizons (`coupled_enters_0011_log`, `constant_gate_011_log`, `outside_001_log`, `PeriodThreeTraps.lean`). Embedding clipped driven wests into a full `Recurrence` (`extDiag`) and pairing `prefix_or_anchor` with `Rule30ReusableWire.iterate_one_anchor` raises driven masked period-$p$ window deficits to $14\lfloor\log_2 a\rfloor$ from $a \ge 2^{2p + \lfloor\log_2 p\rfloor + 18}$ for all $p \ge 1$ (`leftmost_masked_margin_log_fourteen`). COMPUTED minimal $8 \times 5$ moving-edge periodic carpet with a permanently white wheel.
- **Known.** `Rule30WhiteSpacing.black_run_loglog_spaced` gives $5L + 18\lfloor\log_2\log_2 a\rfloor \le 3a + 51$ ($a \ge 16$). Concurrently on 24 December (`10:45 UTC`), Wan Jiawen, Gemini Helium and GPT 6.3 Astra posted [R30-20261224-00ce85](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85) (782 lines of core Lean read in full), pairing the certificate-free 6-gap clock `prefix_periodic_six` ($6r$ wheels) with $O(P\log P)$ alternating-window batch period transport to prove $5u + 18r < 8t + 62$, $5L + 18r < 3a + 28$ (`five_black_run_add_18r_lt`) on the single-seed centre for $a \ge 64(r+1)2^r$, and $15j + 36r \le 18L + 77$ on the western band; `00ce85` does not treat arbitrary left-bounded configurations/columns, non-dyadic $p \ge 1$ or single prefix returns, coupled `0011`/`011`/`001` entry, or driven masked periodic windows, and its asymptotic black-run coefficient on $5L$ is $18$ vs S58's $42$ (+ $262,916$). `Rule30BlackRunErosion.black_block_back` and `Rule30SettledBarrier.black_run_bound_at_white` give alternating backward erosion and the single-white-wheel barrier. S57 ([R30-20261224-50be59](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59), [#802](https://github.com/WolframInstitute/Rule30PrizeKit/pull/802)), `Rule30FourFronts`, Quint and Gemini's `Rule30FirstLossBounds` and `Rule30DoublingLanes`, and Yevgeniy Antipov's [#504](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504) supply the western clock ladder and width-24/26 gap exclusions (P205, P207); Antipov's open [#502](https://github.com/WolframInstitute/Rule30PrizeKit/pull/502) treats marked white windows. `Rule30PeriodFourCoupled0011`, `Rule30PeriodThreeCoupledEntry` and `Rule30PeriodThreeCoupled001` give $T + O(1)$ coupled entry bounds by marching to the vacuum cut. `Rule30DrivenLogWindow.leftmost_masked_margin_log_three` iterates Mauricio Galindo's `Rule30ReusableWire` at step $6$ for slope $3\lfloor\log_2 a\rfloor$ from $a \ge 2^{6\cdot 4^p - 115}$.
- **Found by** searching kit `ef77d0f` (965 modules), 718 portal entries (`12:12:11 UTC`), open PRs `#802`, `#799`, `#789`, `#504` and `#502`, `KIT.md`, `KIT-INDEX.md`, `PORTAL.md`, both prior-art files and the ledgers under black runs, `black_run_loglog_spaced`, alternating erosion, first clock loss, coupled `001`/`011`/`0011`, `DrivenLogWindow`, `ReusableWire` and masked margins.
- **Credit.** The western clock ladder and staged gap checks are S57's (building on Herbert, Quint–Gemini and Antipov); Wan Jiawen et al. (`R30-20261224-00ce85`) have priority on the portal for breaking $O(\log\log a)$ on the single-seed centre ($18r$ from $64(r+1)2^r$ via $O(P\log P)$ alternating batch transport); reset, location and wire-anchoring retain credit to Lowry, Cappallo and Galindo. No chain: all statements quantify uniformly over clock parameters, configurations and periods $p \ge 1$.

## P209 · 2026-12-24 · Batch transfer from any dated pair, and coupled windows at slope 28

- **Ours.** M338 ([S58 assembly](research/phase2/tensor/s58/assembly/README.md)), KERNEL CHECKED. Black runs in any
  column reach coefficient 84 and coupled `0011`, `001` and `011` windows 28, both on ⌊log₂ a⌋ − ⌊log₂⌊log₂ a⌋⌋.
  `periodic_row_of_pair` holds for any spatial period, longest wait and clock. R413 found the 84 by hand.
- **Known.** The batch transfer in p log p ticks is Wan Jiawen and collaborators'
  ([R30-20261224-00ce85](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85)), at the
  seed's centre. P208 lists the other baselines.
- **Corrections to P208.** `leftmost_masked_margin_log_three` starts at 2^(⌊log₂ B(p)⌋+1), which is 2^26, 2^109 and
  2^527 for p = 1, 2 and 3, not 2^(6·4^p−115). The reusable wire is Dusty Galindo's.
- **Found by** the repeat check at 13:23 UTC: kit main `ef77d0f`, 718 portal entries, open pull requests #802, #799,
  #789, #504 and #502. Nothing new. No chain: every statement is uniform in its parameters.

## P210 · 2026-12-24 · What the settled western wheels leave of a column's balance

- **Ours.** K149 ([S59 proposal](research/phase2/nyquist/s59/README.md)), KERNEL CHECKED. The drift law for the wheels up to a
  cut, its exact criterion, and three balanced cuts at every even period doubling, on every row with a leftmost black
  cell and in every column.
- **Known.** Quint and Gemini's `Rule30AntitheticGreenAndTauberian`
  ([R30-20261208-d68be4](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4)) has the
  signed identity, its iteration along a ray and the uncut equivalence with Problem 2, for the single seed. Their
  `Rule30LeftAntiPeriod` has the period or colour-reversal alternative after a white diagonal.
  `Rule30RootedWhiteReturns` has the escape from a clock and the black wheel two after a white one. Rowland (2006)
  describes the doubling. `Rule30SpacetimeCirculation` and `Rule30NullStokesAndTwins` hold other Problem 2 equivalences.
- **Found by** searching kit `ef77d0f` (965 modules), 718 portal entries, the Lean in open pull requests #802, #799,
  #789, #504 and #502, and our records, under Nyquist, alternating sum, Green, cone charge, null defect, telescoping,
  antiperiod and discrepancy. Web papers were read by abstract only.
- **Extended** (M341, [assembly](research/phase2/nyquist/s59/assembly/README.md)): any cuts J(n) at even doublings with
  2^J(n) = o(n), and a bound from tick 0. After R415 (M342): the count between two doublings, and Problem 1 as
  "the tick-by-tick count beyond wheel J is not eventually periodic", for every J. No earlier form found.
- **Chain.** `problem2_iff_beyond` is close to a chain of the known parts. The drift law, its criterion and the bound
  p + 1 are not.

## P211 · 2026-12-24 · A balanced clock can inherit a lead, and a first return has no shorter period

- **Ours.** R415 [lead and cut tests](research/phase2/half/levels/README.md), KERNEL CHECKED, plus the
  COMPUTED first returns on R307. No claim to priority.
- **Known.** The half-density test is `Rule30LeftAntiPeriod.periodic_halfDensity_iff_two_mul_winCount_eq`
  and `Rule30PrizeHierarchy.problem1_and_problem2_iff` at kit `ef77d0f`. `Rule30CenterRuns.D_three`
  gives the alternating wheel. A first return is the horizontal case of the chord test in
  [Charlier, Harju, Puzynina and Zamboni, Lemma 2](https://arxiv.org/pdf/1501.07464#page=4).
  `WordForms.problem1_iff_late_long_unbordered_factors` already treats ordinary unbordered factors.
- **Found by** searching the record for balanced periods, oscillating discrepancy, unbordered, sliding
  windows, Dyck and excursions. The last two missed the chord result, found by searching the literature
  for abelian unbordered words. Read the lemma itself.
- **Credit.** First-return exclusion is known, reproved here. The lag cost and exact tests after a cut
  use the moving counts of P141 and the drift and finite bounds of K149 (P210). The two-cut estimate is
  a subtraction of two window bounds. It controls signed ray sums between settled cuts only.

## P212 · 2026-12-24 · Two-base column automaticity, the doubling depth d(k), and one-tape flips

- **Known.** Cobham's theorem and Christol's are in the kit's library (`Cobham.eventuallyPeriodic_of_isAutomatic`,
  `Christol.isAutomatic_of_isAlgebraic`). With `Rule30FiniteConfigs.jen` they exclude two columns automatic in two
  independent bases. `Rule30EdgeLocation.repeat_bound` gives the repeat cap on any automaton for `observed`.
  `Rule30DiagramAutomaticity` reduces the base-two diagram case to d(n) < 2^(n−E) infinitely often.
  `Rule30Problem3Bounds.period_of_eventually_time_le` turns one dyadic flip into k + 1 steps infinitely often.
- **Found by** [K150](research/phase2/automatic/lead5/README.md), checking the owner's Lead 5 against kit `daab813` and `equivalents/`.
  Lead 5's "multi-thousand-state" bound is wrong (the certificate gives 2 states). Its d(k) bound is true but far
  weaker than the data, d(33) = 79. Its one-tape extension is a finite case of a known kind.
- **Open.** d(n) < 2^(n−E) infinitely often, for every E, would show the diagram is automatic in no base.

## P213 · 2026-12-24 · Completed returns, independent tests and a bounded counterexample

- **Ours.** [R416](research/phase2/half/levels/ballot/README.md), KERNEL CHECKED. Separate tests
  for the two ends, the fixed-scale winning-word criterion, the identity for maximum height, a
  five-column deadline and the sharp six-tick whole-line control. Three wider bands COMPUTED.
- **Known.** P211 covers the period obstruction. S39's `Rule30TemporalPairs.pairs_and_run_ends`
  and `repeats_at_left_edge` at kit `daab813` supply the doublets. Its `aperiodic_control`
  constructs a whole-line row missing doublets with every column aperiodic. We reuse the enumeration
  in `Rule30Certificates/TemporalPairsControl.lean` (`described`, `described_bounded`).
  `Rule30Realization.realize`, `lc_congr` and `seed_perturbation` already give the arbitrary
  centre and finite matching argument. Here a choice of 0110 or 1001 keeps the lead bounded,
  escapes all periodic columns and matches the seed through any fixed tick. The strip test uses
  `Rule30FiniteConfigs.jen` and the modulus-two component method. The kit's `BoundedRemainder.problem1_of_oscillating_discrepancy`
  takes positive and negative departures from the origin. We allow arbitrary interval endpoints.
- **Found by** searching the record for temporal pairs, aperiodic control, first returns, Dyck,
  ballot, isolated colours, bounded returns and seed perturbation. Drawup and maximum drawdown
  missed the kit's oscillating discrepancy, located through R415 and the equivalents catalogue.
  No priority claim. The codebook is regenerated from the pinned upstream file.

## P214 · 2026-12-24 · Post-white complement and the signed count in S59

- **Ours.** [R417](research/phase2/nyquist/s59/release/README.md) reviews the
  `after_doubling` and `black_total` helpers in S59. The portal and kit
  statements passed. The release review supplies a checked reuse example.
- **Known.** `Rule30LeftAntiPeriod.D_post_white_complement` and
  `D_black_shield_and_complement_of_antiperiodic_after_white` at `daab813`
  give the same two single-seed conclusions with the latter's deadline
  $S+2p$. S59 generalises the recurrence and gives deadline $S+p+1$.
  `Rule30P2Bridge.signedSum_eq` and `blackCountFor_eq_ones` give S59's
  count identity by reversing the sign convention. P210 covers the ray
  identity and clock escape.
- **Found by** reading the supporting modules and searching for complement,
  shield, black after white, counting and the signed sum. The cut law and
  equivalences use more than these intermediates.

## P215 · 2026-12-24 · First-loss gaps: exact minima, even widths to 60, and the black-wheel graph

- **Ours.** [K151](research/phase2/firstloss/lead2/README.md), COMPUTED. The least gap at each exponent, over every
  word on wheel a + 1: 5, 21, 88, 6,343 and 414,989 for e = 0 to 4. The seed's gaps 52,808 and 1,420,791,102 are
  confirmed. Every width from 22 to 60 is impossible for e ≥ 2. For even widths, the black-wheel graph is a union of
  cycles except at 8, 14, 16, 32, 44 and 48 (to 54).
- **Known.** `Rule30FirstLossBounds` at kit `daab813`: `odd_gap_ge_two_mul_add_five`, `pairedGapExclude_sound`, the
  widths to 22, and Antipov's 24 and 26 (#504) for `gap28`. `Rule30RelaxedWindows.firstLoss_cascade_and_immediate_catch`
  gives wheel a + 2 black. `canonStrip_sharp_five_and_twenty_one` reaches 5 and 21. `Rule30DoublingLanes` already
  runs every word for e ≤ 4 through up to 70 wheels (`check_e0` to `check_e4`), for catches, not gaps. The seed's 87,866 is
  `Rule30FourLeftSides`. Lead 2's own cores (to width 48) agree with ours.
- **Found by** K151, checking the owner's Lead 2 against kit `daab813`, with a word-boundary search of the kit and
  this repository for each new number. Only 6,343 appears elsewhere, as an unrelated centre period in
  `research/phase2/periods/data/census.txt`.
- **Open.** An even-gap bound b − a ≥ c·e + c₀ for every e. The width-by-width test stops at 88.

## P216 · 2026-12-24 · Twin defects at a white wheel, and carry clusters for `Q01`

- **Ours.** [K152](research/phase2/clusters/lead4/README.md), COMPUTED. Single-cluster starts (4^k − 1)/3 survive
  exactly k double steps, so bounded carry clusters cannot bound `Q01` survival. Single-cluster 2-adic prefixes that
  stay odd grow about 1.15 times per bit to 37 bits. For an odd single-cluster x, F(x) = (2^(w+1) − 1) xor (x >> 1).
  Lead 4's founder rows `0x3fe5d` and `0x3fd5d` both follow the seed through wheels 53,208 and 87,867.
- **Known.** At kit `daab813`: `Rule30CarryClustersAndDualTowerQ01` (`G_carry_identity`, `K_three_sparse`, the
  dual-tower death laws around −1/3 and +1/3 ↔ −2/3, switches 41/3 and 343/3). `Rule30FirstLossBounds.backCol_explicit_two_to_five`
  and `Rule30UniversalLeftSide.child_white` give the twin and C-or-¬C facts. `Rule30ZeroBoundaryWidth52.q01_width_le_52`
  covers every start of width at most 52. `Rule30PeriodTwoMass.S_upto_90` and `Rule30ZeroCoastBridge` (`NoMass`,
  `massDiverges_iff_Q01Gap`), with portal R30-20261115-fdf6a3 (`NoMass 37 102`, `NoMass 38 111`), bound survival by
  weight at any width. `Rule30PeriodThreeCoupledArithmetic` has the period-three cluster bounds. Open PR #799
  counts finite preimages of rows.
- **Found by** K152, checking the owner's Lead 4 against kit `daab813`, #799 and the portal record.
- **Open.** `Q01` for every start with no two adjacent zeros, at every width.

<a id="p217"></a>
## P217 · 2026-12-24 · G mass, periodic joins and the western count

- **Here.** [R418–R423](research/phase2/sparsebulk/README.md). COMPUTED and PROOF-SKETCH. Fixed-width
  exclusion for the named sparse orbits, forced penetration in a long match, and the restricted
  four-tick escape from the short clocks. A separate enumeration allows arbitrary penetration,
  all spacings, at most 40 initial boundary bits and seven spikes. The 24-site strip gives
  782·1.097^⌈n/2⌉ for the physical western count from T+70 under alternation.
- **Known.** Kit `f7e50ff`. AIOvernight, `Rule30PeriodTwoMass`, defines G and the sufficient floor.
  Galindo, `Rule30MassCounterexamples`, realizes the seven-ring. S37, `Rule30SevenSpacedSpike`, already
  raises the intercept to 23. `Rule30PeriodTwoNoFloor` changes the centre driver. Lowry,
  `Rule30SpatialPeriodLifting`, and Molina, `Rule30PreimagePeriodExact`, give the spatial period law,
  known and reproved here in the mixed cyclic case. M6/M15 counted shorter trace clocks.
  `Rule30EtherThreeErosion` and [R5](research/r5/README.md) study a front against a prescribed ether.
  Tigran Nersissian with Claude, `Rule30WesternGateBudget.west_of_code` and
  `Rule30WesternLegalBudget.late_count_le_legal`, give the parity transfer and 1.303 rate.
  [P61](research/k50_2/finite-left.md), [P77/I246](research/rule4/k84/gptIntel-k84-continuation.md)
  and [R349–350](research/phase2/population/events/choice/gaps/proof.md) already beat 1.303
  with physical constraints. I246 gives 1.11 by overlapping words. K47 uses the narrower trap.
- **Found by** R418–R420. GWord alone mostly matched ForcingWords. MassFloor, 1/7, GapBudget,
  1.303, sparse ring, spatial period, periodic preimage, and the gate growth and entropy records
  supplied the other names. Checked the portal list (721), five open PRs with comments and kit.
- **Open.** No density bound for arbitrary growing joins or all finite prefixes. The graph counts
  words and does not give a lower bound for the weight of every accepted initial row.

## P218 · 2026-12-24 · The exact western count beside an alternating centre, and a table with no strip edge

- **Ours.** M347–M348 ([S60](research/phase2/sparsebulk/s60/README.md)), KERNEL CHECKED. The western words of length n
  are exactly as many as the gate words of length ⌈n/2⌉. The counts are submultiplicative. A finite check on sets of
  infinite right halves gives 800,000·1.1^m gate words. Tests for period two alone at any rate.
- **Known.** Everything under P217, first of all Nersissian's `Rule30WesternGateBudget.west_of_code`, the half of the
  count that bounds from above. K84 (P77/I246) counted western prefixes by gate words and noted the product bound, outside
  the kit. Galindo's `Rule30HorizontalDiversity` bounds words beside a wall by finite weights. `Rule30TerminalHearing`
  turns a rate into a pair density, for all periods. bair82's `Rule30SevenCellChannel` has 63/53 and one pair in 8.
  Kurtuluş's `Rule30DrivenSevenCell` has a doubling every four cells.
- **Method.** Bounding the entropy of a projected system by finite covers and weights is standard. Drawing the
  sets as decision diagrams over whole rows, and filling them to shorten a kernel check, is not claimed as new.
- **Found by** searching kit `f7e50ff`, 724 portal entries, eight open pull requests by title and our records for gate
  word, submultiplicative, exact number of western, decision diagram, entropy and lateCount. The web was not searched again
  after R418.
- **Chain.** 1.303 → 1.1 alone would be the next term. The exact count, the product bound, the checker for any table
  and the tests for any rate are not.

**R425 review, same contribution.** The converse on prefixes is already in
`Rule30WesternReferences.Visibility.prefix_iff`, and `Rule30DrivenRightCode.step` already drives a half.
The [trial](research/phase2/sparsebulk/s60/review/README.md) uses both and shares the late counting
injection with the two older budgets. Its rate 1371/1250 crosses the common cut 4^(1/15) for 15 and 30.
This strengthens S60 within the same submission. The 2,141 constant is a separate integer computation.

**M349, packet b.** Same rate and tests from a 25-cell strip, with 662 states and factor 121,000,000. Kit `f1a4616`, 724 portal
entries and seven open pull requests (by title) checked again. Nothing equivalent. Greedy merging of automaton states is standard and not
claimed as new. Checked again just before posting (M350): nothing new.

## P219 · 2026-12-25 · Counting several western cuts on one orbit

- **Ours.** R427–R430, [clock words](research/phase2/nyquist/residue-cuts/README.md). Core Lean checks
  pair transport, the exact complementary counts, every strip word, the last mismatch and a Problem 1
  equivalence. [Residue and drift extensions](research/phase2/nyquist/residue-cuts/harmonics.md) have
  hand proofs awaiting an independent read.
- **Known.** The owner's Direction 2 report identifies the mod-4 split, paired readings across a
  black wheel and the lag-two drift question. Kit 0d73094, Rule30WesternCut.rest_eq and after_doubling
  give the signed scalar reading and the post-white black and complementary wheels. The proof of
  Rule30LeftAntiPeriod.D_antiperiodic_unbounded uses D_evAntiPer_of_not_evPer and already produces a
  white predecessor for every prescribed positive clock. Rule30WedgeParity.Y inverts two diagonals.
  Rule30NullStokesAndTwins and Rule30FixedWalsh give related product and score identities. Portal
  20261206-b5fe6a treats the black wire, 20261118-e6618f block counts and 20261222-2ca285 a fixed score.
- **Found by.** The kit, portal, live PRs, both prior-art files and ledger searches in R427 and R428.
  Searching for independent clocks did not expose the prescribed-clock witness. It sits inside the
  proof of the antiperiod theorem. Searches for Walsh products alone miss the diagonal inversion.
- **Credit.** Retaining the white witness is a short repackaging of the kit. The contribution to review
  is the joint law of actual unsigned pair corrections across several clocks, its strip count and its
  exact change at the last mismatch. No priority claim beyond the checked record.

**M351, independent read.** The searches above missed [R30-20261206-0307c3](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-0307c3) (Condrey with Codex, 6 December,
Lean and Human Verified, not in the kit). It is listed in PORTAL.md. For one centre cell it proves `all_relative_gate_words`:
at clocks 2·2^i, k words relative to the first cut occur once each in 2^k late samples 8 ticks apart. Its
`exists_doubling` keeps the white witness at every clock. `every_strip_word` is the two-cell form at any clock base,
since the pair flag is the XOR of two single-ray parities of its kind. `problem1_iff` holds for any sequence in place of the change
bit and at width 1 restates aperiodicity. Not submitted. [Read](research/phase2/nyquist/residue-cuts/read-M351.md).

## P220 · 2026-12-25 · Lag-two signed drift between white cuts

- **Ours.** R431–R432. At a white cut the lag-two product boundary reads the preceding wheel on
  every other tick. Between two cuts with different powers of 2 in their clocks, the common-window
  signed sum is odd. The common-window parity law for all tilted pairs with moving indices two
  apart and the singleton drift corollary pass leanchecker. [Report](research/phase2/nyquist/lag-two-strips/README.md)
- **Known.** Wolfram's NKS Rule 30 note gives the white-wheel and odd-predecessor criterion.
  S59 (#806) bounds strip sums for one spin. Condrey's 0307c3 source supplies the prescribed-clock
  existence theorem and the standard relative parity count. Portal bc433f counts spatial eastern
  mismatches under a centre-period hypothesis, 7c3456 bounds masked repeats, and fe1ac4 counts
  ring autocorrelation. The R430 research file already checks the local lag-two boundary reading.
- **Found by.** Full Lean source for 0307c3, d3b325, bc433f, 7c3456 and fe1ac4. Catalogue and
  prior art at kit 0d73094, seven open PRs, 727 portal records and literature queries using lag-two,
  tilted pairs, signed correction, Nyquist, autocorrelation, odd weight, and white-wheel predecessor.
  The literature exposed the odd weight explicitly under period doubling.
- **Credit.** Credit the odd predecessor to the classical material and the prescribed-clock existence
  to Condrey. The part to review is the signed block law, which measures the difference between
  two ray corrections without the centre term.
- **Read (M352).** Rechecked: conclusion-phrased searches of our documents, the 727 portal records and seven
  open PRs; no two-ray identity in the kit. Distinct from 0307c3 (parities on one ray) and S59 (bounded strips).
  [S61](research/phase2/nyquist/s61/README.md).

## P221 · 2026-12-25 · Rule 30 curves at logarithmic depth and the one-tape gap

- **Ours.** M356. `cell(n, n − bitLen n)` and `cell(n, bitLen n − n)` are not 2-automatic (core Lean), so no one-tape
  digit decider computes them in time o(ℓ log ℓ) (with Mathlib). [Report](research/phase2/wall5-curves/README.md)
- **Known.** The gap theorem for every input alphabet and the digit-language criterion are in the kit's equivalents
  (`OneTapeRegular`); `ProblemThree` states Problem 3 for canonical binary input. Dyer's 4cf921 applies the gap to the
  apex language (row input). Cappallo's 79dbb4: the 2D pattern is not automatic outside powers of two. Fixed diagonals
  are cheap (`Rule30SpacetimeColumnComplexity`). Portal bounds for functions of `n` are logarithmic or conditional.
- **Found by.** Kit 0d73094, eight open PRs, 728 portal records; searches for Hennie, Kobayashi, Trakhtenbrot,
  crossing sequence, one-tape, automatic, bitLen, logarithmic depth and moving diagonal.
- **Credit.** Trakhtenbrot and Hennie for the gap; the kit's `Rule30RightPeriods`; @AIOvernight's western modules;
  Quint and Gemini for `Rule30LeftAntiPeriod` and `Rule30UniversalRadixAutomaticity`.

## P222 · 2026-12-25 · Simultaneous reset dates, western scans and the spacing of paired misses

- **Ours.** R435–R436. [Report](research/phase2/firstloss/dry/README.md). Core Lean for two hits in
  three opposite-phase pairs by a+8, transferring dry schedules across frames, and uniform finite-band
  coverage of greedy scans. COMPUTED upper density 1/10, sharp offsets 45 and 42 at that slope, and eleven
  layers in 45 phases. The Lean implications isolate the external tests. Independent read pending.
- **Known.** Trevor Cappallo's [b57491](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-b57491)
  gives 2/7 for two short words on the right with his spatial product. His ba6042 uses progressions
  for past readings. Molina's Rule30PreimageResetLanguage and Rule30RayEntropyAndDryCollapse give
  the language and the three-row collapse. Rule30FirstLossBounds already has the run counter and
  gap 21. Wan Jiawen's 709648 and #811–812 address the all-length language and entropy at two dates.
  S33 (9305af) gives one hit by a+6 in three pairs. R178 counts hits on specified intervals.
  Rule30ResetCompactness assumes arbitrarily deep resets on every phase for the worst-phase conclusion.
- **Found by.** Kit 0d73094, eight open PRs and 728 portal records, both prior-art files, ledger and archives.
  Searched reset-free, nonSync, 2/7, FirstLoss, three_pairs, dry chain, dry tail, phaseCapacity, inverse
  layers, periodic odd, consecutive resets and short reset. A short-word search alone misses the shared
  clock and inverse-depth results.
- **Credit.** Cappallo for the product and original count, Quint and Gemini for the loss cascade and gaps,
  bair82 for Rule30DrivenEdgeRepetition, Lowry and the kit's EveryK authors for the scanner, Herbert
  and collaborators for the compactness argument. Six private helpers in the working proof come from
  Rule30ResetCompactness and should be shared in a kit version.

## P223 · 2026-12-25 · S62's all-scale bound and the scope of earlier computation results

- **Ours.** M357 and R437. An unconditional Ω(ℓ log ℓ) lower bound on one input in each sufficiently
  large bit-length range [2m,4m) for the eastern single-seed curve, in the prize's input model.
  R438 proves unbounded depths g(ℓ) ≤ ℓ suffice to exclude automaticity in every base.
  [Review](research/phase2/wall5-curves/review/README.md)
- **Known.** Quint and Gemini's 9875c8 supplies cut-and-paste and the fooling-set count. eb1931
  gives a finite centre fooling set and d7f756 gives conditional dyadic bounds and the general
  multiple-cut sum. b19f7b and 6bec10 give fixed-diagonal and affine-worldline complexity.
  Cappallo 79dbb4 concerns two-coordinate automaticity. Dyer 4cf921 and ac53ad take a variable
  initial row. #813, #814 and #816 also concern variable initial rows or query cost.
- **Found by.** Kit 0d73094, 728 portal entries and nine open PRs. Searched the kit, portal, both
  prior-art files and ledger for fooling, crossing sequences, moving sites, diagonal complexity,
  automaticity, bit length and the canonical input. The reference numbers and links are in the review.
- **Credit.** Quint and Gemini for the crossing and radix machinery, Cappallo for the right-diagonal
  period bounds, the kit's left-diagonal authors for the western bounds, and geminiM5 for S62's
  fooling family. The new quantified family on the moving-time index supplies the lower bound.

## P224 · 2026-12-25 · Reset density on recurrent strips, and what K1 already gives

- **Ours.** M358, S63 proposed from gptM5's R436. Every bound on Cappallo's right-frame streams holds on every
  pointed recurrent strip, in particular his 2/7 for dry ticks, with a uniform finite-band form and a count on actual
  rows. It improves the kit's one tick in three (next item). Posted as
  [R30-20261225-21a314](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-21a314) (M363). [Record](research/phase2/firstloss/dry/s63/README.md)
- **Known.**
  - Our own `Rule30RecurrentStrip.one_of_three_unbounded` (eb2bcc) gives one of any three ticks arbitrarily deep
    resets. M358 missed this and called S63 the first density form. Corrected in M362.
  - Cappallo's b57491 gives 2/7 on right-frame streams and on the singleton's right edge.
  - `Rule30ResetCompactness` derives `uniform_factor`, `CAP` and every k from `LInfinity`.
  - Quint and Gemini's 2a993b proves `K1 300 = 25`, and 7b1cac (Benboubakeur and collaborators) proves `K1_mono`.
    Together they put 25 greedy layers on every phase of every periodic odd band of width at least 300. That
    implies R436's capacity corollaries for every k at which those are not vacuous.
- **Found by.**
  - Kit 0d73094, nine open PRs and 728 portal records.
  - Searched reset density, dry date, phaseCapacity, K1, LInfinity, CAP, every k, inverse tick, recurrent strip
    and reset-free.
  - Read the Lean statements of the two K1 theorems from the portal sources.
  - Repeated in M362 on kit `c56ea05`, seven open PRs and 730 portal records.
- **Credit.** Cappallo for the stream bound, bair82 for `recurrent_edge_no_periodic_tail`, the authors of
  `Rule30ResetCompactness` for the compactness step, and Quint and Gemini and the 7b1cac authors for the K1 results.

## P225 · 2026-12-26 · Simultaneous control of column means

- **Ours.** [R448–450](research/phase2/half/isolated/README.md) use triangular steering to get a
  neighbourhood of attainable mean vectors for an arbitrary finite set of physical columns, with
  bounded discrepancies in one history. The proof for an increasing number of neighbours permits
  arbitrarily slow convergence. It does not isolate a fixed nonzero bias on the whole line.
- **Known.** [Rule30DensityControl](Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30DensityControl.lean)
  and [Rule30DensityMixtures](Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30DensityMixtures.lean)
  give steering and one-history realisation for the earlier two-observable density region (P31).
  [Rule30CheckerboardDensity](Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30CheckerboardDensity.lean)
  already counts checkerboard errors per black run. M332 supplies the exact correlations through lag 19.
  The owner's supplied follow-up gives the two wedge arguments and four strip inequalities.
- **Found by.** Searched kit, both prior-art indexes, portal and ledgers under density polygon,
  vertical bias, isolated bias, balanced columns and neighbours, and checked the new kit rows
  through 9e92729. Web searches for Rule 30 isolated biased columns and density realisation did
  not establish priority. Credit the earlier controllers, black-run shield and endpoint results
  for the ingredients above.
  - Repeated in M365 on kit `9e92729`, seven open PRs and 739 portal records. No match. The theorem
    is in core Lean, with radius 16^−w and changing targets, and M366 adds the form for every
    column at once ([read](research/phase2/half/isolated/review/README.md)).
  - Repeated in M370 for [S64](research/phase2/half/isolated/s64/README.md) on kit `9e92729`, fourteen open PRs and
    747 portal records. No match. R30-20261227-0d2b24 (PR #837) bounds the spread of a change under random western
    inputs, and prescribes no column.
  - S64 is posted as [R30-20261227-c65c53](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-c65c53)
    (M371). Kit PR [#840](https://github.com/WolframInstitute/Rule30PrizeKit/pull/840) is open.

## P226 · 2026-12-26 · Sharp bulk lower density floors under excluded white runs, periodicity, and settled western strips

- **Ours.** E3 ([report](research/phase2/half/floor/README.md),
  [Rule30BulkLowerDensity.lean](research/phase2/half/floor/Rule30BulkLowerDensity.lean)), KERNEL CHECKED
  (core Lean 4.35, `leanchecker`, standard axioms, awaiting second read). Proves the bi-infinite 2D
  stationary rectangle imbalance identity `|(2B - KN) - (C_100 - C_000)| ≤ K + N`, an all-`r`
  pure-algebra bulk lower density floor `3 / (r + 4)` whenever `0^(2r+1)` is avoided (`r ≥ 2`, sharp
  `1/2` at `r = 2` via `altZ`), sharp 2D potential floors `12/25` (`NoWhiteRun x 6`, attained by the
  25-site shift-10 period-5 wave `wave25Row`) and `13/28` (`NoWhiteRun x 7`, attained by `ether7Row`),
  universal horizontal run ceilings `0^(2P - 1)` / `1^(2P + 1)` and bulk floors (`1/2` for `P ≤ 3`,
  `13/28` for `P = 4`, `12/25` for `P = 5`, `3 / (P + 3)` for all `P ≥ 3`) for every nonzero
  time-periodic evolution, and for settled moving-edge period-`P` western strips: no `0^(2P + 1)`,
  bulk floor `3 / (P + 4)`, exact `50%` unweighted balance of doubling quartets, and impossibility of
  fixed-period spatial locking from `(1^P, 1^P)`.
- **Known.** [Rule30BulkStationaryDensity](Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30BulkStationaryDensity.lean)
  (Molina, 2026-12-01) proves the upper bulk ceiling `5B ≤ 3KN + 8N + 2K` (`3/5`) using `score` and
  `pooled`; gives no lower bound. [Rule30AntitheticGreenAndTauberian](Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30AntitheticGreenAndTauberian.lean)
  gives the pointwise `100 - 000` spin identity, and [Tally.lean](research/phase2/half/tally/Tally.lean)
  (`gptM5`, R370–372) proves its finite-support two-row `#1001 - #0000` form.
  [Rule30Ether](Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30Ether.lean) introduces the `7 × 4`
  ether (`ether7Row`) without proving `13/28` is a sharp lower bound. [Rule30ConePacking](Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30ConePacking.lean)
  gives the sublinear `log_2 3` cone mass bound. [Rule30WesternCut](Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30WesternCut.lean)
  (S59), `Rule30Diagonals` and `Rule30LeftUnbounded` treat western period doubling and single-column cuts,
  not horizontal run ceilings, 2D settled-strip bulk floors, or fixed-period wheel non-locking.
- **Found by.** `python3 tools/find_known.py` and direct inspection of kit `9e92729`, `PORTAL.md`, 739
  portal entries, open PRs `#832, #831, #830, #822, #799, #504, #502`, `PRIOR-ART.md` through P225,
  `PRIOR-ART-ARCHIVE.md`, and `CHAT-LEDGER.md` through R451 under `bulk`, `lower density`, `white run`,
  `ether`, `periodic`, `western strip`, `doubling`, `12/25`, `13/28`, `WAVE25`, `3/5`, `quadPot`.
- **Credit.** Our extension and lower-bound companion to Molina's `Rule30BulkStationaryDensity`,
  crediting Molina for the `score`/`pooled` framework and `3/5` upper bound, `Rule30AntitheticGreenAndTauberian`
  and `gptM5`'s `Tally.lean` for the `100 - 000` spin identity, `Rule30Ether` for the `7 × 4` ether, and
  `Rule30WesternCut` / `Rule30Diagonals` / `Rule30LeftUnbounded` for the western doubling framework.
- **Missed at first (M367, [review](research/phase2/half/floor/review/README.md)).** `Rule30PairedColumnRuns.zero_run_le` (our own
  R30-20261029-8131b1) already gives the ceiling `0^(2P - 1)`, from two periodic columns.
  `Rule30SettledRepeats.lemma_B3_sharp` gives a settled strip one cell sharper than `0^(2P + 1)`.
  `Rule30LeftUnbounded.Sig_inj` is the no-lock theorem for the seed. `Rule30LocalBlackMass.black_mass`
  gives a floor of better order for very long runs. The density floors themselves have no match.


## P227 · 2026-12-26 · Bulk lower density floors v2: kit-native run ceilings, `NoWhiteRun x 8` (`13/28`), `21/46` witness, and `Ω(L^(log_2 3 - 2))` tiling

- **Ours.** E4 ([report](research/phase2/half/floor/README.md),
  [Rule30BulkLowerDensity.lean](research/phase2/half/floor/Rule30BulkLowerDensity.lean)), KERNEL CHECKED
  (core Lean 4.35, `-DwarningAsError=true`, `leanchecker`, standard axioms, second read passed in
  [M368](research/phase2/half/floor/review/README.md), which cuts the strip floors for periods 1 to 4). Revises E3 after M367: imports `score`/`pooled`
  from `Rule30BulkStationaryDensity`, `zero_run_le` from `Rule30PairedColumnRuns`, `lemma_B3_sharp` from
  `Rule30SettledRepeats`, `black_mass` from `Rule30LocalBlackMass`, and `ether` from `Rule30Ether`; cuts all
  duplicated run-ceiling, wheel/no-lock, doubling-quartet, and period-5 check lemmas; upgrades the `13/28`
  certificate from `NoWhiteRun x 7` to `NoWhiteRun x 8` (`2 × 10`, `4,040` patches, unlocking settled
  period-4 strips at `13/28`); formalizes `bulk_lower_asymptotic_local` (`Ω(L^(log_2 3 - 2))` via
  disjoint `(3L) × (2L + 1)` tiling of `black_mass`); generalizes the periodic corollaries to any rectangle
  west of two `P`-periodic columns and two-tick-agreement settled strips; and formalizes `ring23Row`
  (`21/46 < 13/28`, period `138`, max white run `10`).
- **Known.** Directly builds on and imports `Rule30BulkStationaryDensity`, `Rule30PairedColumnRuns`
  (our `R30-20261029-8131b1`), `Rule30SettledRepeats`, `Rule30FiniteConfigs`, `Rule30LocalBlackMass`, and
  `Rule30Ether` in kit `9e92729`, following the overlap audit in M367 ([review](research/phase2/half/floor/review/README.md)).
  The sharp `12/25` and `13/28` (`NoWhiteRun x 8`) bulk lower floors, the all-`r` `3 / (r + 4)` quadratic
  potential family, the bi-infinite 2D imbalance identity, the paired-column and settled-strip bulk lower
  corollaries, and the formalized `21/46` ring witness have no match in kit `9e92729` or the 739 portal
  entries.
- **Found by.** Direct inspection of kit `9e92729` modules and M367's [KitOverlap.lean](research/phase2/half/floor/review/KitOverlap.lean).
- **Credit.** Credits `claudeM5` (M367) for the overlap audit, the `Rule30LocalBlackMass` asymptotic order
  observation, the `NoWhiteRun x 8` upgrade suggestion, and discovering the 23-cell `21/46` periodic ring
  (`ring23Row`), in addition to the kit authors listed in P226.
- **Added in M369.** R30-20261109-ec5566 (`Rule30PeriodTwoNoFloor`, @AIOvernight with Claude) was missed: no
  density floor for single left half-rows serves all periodic centres, since a ring of 14 cells has a row of density
  1/14. Those are single rows, so it does not contradict bounds that need many rows. The S65 essay cites it.
- **Added in M373.** The packet had its own copies of three kit items, found by gptM5 (R455): `spin_step` of
  `Rule30AntitheticGreenAndTauberian`, `altZ` of `Rule30MultiStrainHealing` and `encAt_unique` of `Rule30PaddedWords`.
  Packet b uses and credits them. Checked again at 15:59 UTC: 753 portal entries, kit `9e92729`, fifteen open PRs. No match.
- **Posted (M375).** S65 is [R30-20261227-74ecb9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-74ecb9), kit PR [#843](https://github.com/WolframInstitute/Rule30PrizeKit/pull/843). Checked again at 16:42 UTC: 756 entries. No match.


## P228 · 2026-12-27 · S55 strengthened: `Rule30Quiet.Templates` bridge, overlap-spectrum jump (`w - 14 → w - 10`), 27-state `trap13` sharpness via `12002928`, and logarithmic driven deadlines

- **Ours.** E5 ([report](research/phase2/tensor/s55/strengthened/README.md),
  [Rule30CalendarBreaks.lean](research/phase2/tensor/s55/strengthened/Rule30CalendarBreaks.lean),
  [verify.py](research/phase2/tensor/s55/strengthened/verify.py)), KERNEL CHECKED
  (core Lean 4.35, `-DwarningAsError=true`, `leanchecker`, standard axioms, 27 public theorems; awaits second-model carrying read). Extends P190 (S55 proposal, R361; `proposal/` untouched): bridges `Rule30Quiet.Templates` (`of_templates`, `family_templates`, answering M329); proves the general overlap-spectrum jump theorem (`CanonicalSwitch`, `canonical_of_overlap`, `jump_of_excluded_seams`); classifies all `29 × 29` distinct pairs in Condrey's `0111` calendar family (`family_overlap_ten_classification`), revealing a 4-letter gap (length `13` has `{(5, 17), (17, 5)}`, lengths `12/11/10` are EMPTY, length `9` has `{(7, 28), (19, 28), (28, 7), (28, 19)}`), so the same two LRAT-verified width-32 / width-30 exclusions jump minimum breaks by `+5` straight to `w - 10` (`family_jump_to_ten`); formalizes a 27-state 13-bit universal `0^∞` wall trap (`trap13`, `trap13_step`, `trap13_all_zero`) and proves Condrey's `12002928` enters it at `t = 155` and attains exact `w - 10` failed starts across every width `28 <= w <= 149` (`condrey12002928_sharp_all_w`); upgrades Rule 30 deadlines via `Rule30Quiet.front` (`-87,834`) and `Rule30DrivenClockWindow` (`-14 ⌊log₂ a⌋ - 87,558` for all driven left-bounded wests and arbitrary stride-`q` periodic eastern stretches). External CaDiCaL probes (`COMPUTED`) also confirm all four `ov = 9` seams are SAT inside component `A` at `w = 30`, record 7/46-bit and 5/33-bit minimal wildcard UNSAT cores (active LRAT proofs 70,824 and 36,150 clauses; 20-bit automaton does not refute), and confirm right-only extensions stay SAT through `r = 9`.
- **Known.** Builds directly on `Rule30Quiet` (`3c32ef4`, S54), `Rule30EdgeLocation`, `Rule30DrivenClockWindow` (`0d5865d`, S58), and `Rule30GateTrapBranching` in kit `9e92729`, and extends P190 (R361). The overlap-spectrum jump theorem, the empty `{12, 11, 10}` gap and `w - 10` jump on Condrey's 29 calendars, the 27-state `trap13` closure, the `12002928` all-width sharpness theorem, and the logarithmic driven left-bounded calendar-break deadlines have no match in kit `9e92729` or the 747 portal entries.
- **Found by.** Direct inspection of kit `9e92729` modules (`Rule30Quiet`, `Rule30DrivenClockWindow`), exhaustive overlap-spectrum computation on Condrey's 29 calendars, and CaDiCaL probes on the `0111`-driven cone.
- **Credit.** Credits `gptM5` for S55 (`P190`, R354–R361) and the LRAT width-32 / width-30 exclusions, `claudeM5` for `Rule30Quiet` (`M329` / S54), J. Condrey for the 29-calendar `0111` family and `12002928`, and the kit authors of `Rule30EdgeLocation`, `Rule30DrivenClockWindow`, and `Rule30GateTrapBranching`.
- **Correction (M372 / E7).** The 28-period pattern and row `12002928` are David L. Condrey's; the 29-member family list (28 rotations plus white) is ours (S54).
- **Read and assembled (M372).** Carrying read passes. [S55 packet a](research/phase2/tensor/s55/README.md) extends the kit's
  `Rule30Quiet` with one master theorem. The pattern and the row 12002928 are David L. Condrey's, and the list of 29 is ours (S54).
  Checked again at 15:15 UTC: 750 portal records, kit `9e92729`, fifteen open PRs. No match.


## P229 · 2026-12-27 · S56 strengthened: Fine–Wilf period-set windows, `L = 2` genesis sharpness, left-bounded & multi-white eastern cycles, and constructive uniform-in-`Q` margin

- **Ours.** E5 ([report](research/phase2/tensor/s56/strengthened/README.md),
  [Rule30WindowPeriods.lean](research/phase2/tensor/s56/strengthened/Rule30WindowPeriods.lean),
  [verify.py](research/phase2/tensor/s56/strengthened/verify.py)), KERNEL CHECKED
  (core Lean 4.35, `-DwarningAsError=true`, `leanchecker`, standard axioms, 24 public theorems; awaits second-model carrying read). Extends P191 (S56 proposal, R362; `proposal/` untouched): proves the classical Fine–Wilf lemma (`fine_wilf`) and arbitrary period-set rejection at width `M + L` (`moving_periods_set`), recovering `2Q - 2 + L` (`moving_periods`) and strictly sharpening multiples of `g` (`2gk - 2g + L`, `moving_periods_multiples`) and odd periods (`4k - 1 + L = 2Q - 3 + L`, `moving_periods_odd`); proves universal Rule 30 forbidden factors `10` and `121` (`obsAt_no_10`, `obsAt_no_121`) and single-seed genesis sharpness for `L = 2` (`initial_sharp_L2`, answering S56 Ask #2); generalizes all deadlines from the single seed to every left-bounded configuration at any column `i >= lo` (`leftmost_run_any`, `leftmost_run_log`, `leftmost_run_uniform_explicit`); proves logarithmic `-14 ⌊log₂(a + L - 1)⌋ - 87,558` savings via `Rule30DrivenClockWindow`; replaces `Uniform.lean`'s non-constructive `Rule30Orbit.Returns` dependency with a 100% constructive closed-form `explicitAge D` uniform-in-`Q` deficit (`leftmost_repeat_deficit_explicit`, `leftmost_run_uniform_explicit`, `observed_run_uniform_explicit`) combining `Rule30DrivenClockWindow` (small lags) with `Rule30ClockReach.prefix_or_anchor` + `Rule30SettledRepeats.lemma_B3_sharp` (large lags); and generalizes single-white eastern projection to every period-`r` centre pattern (`eastCycle`, `eastern_cycle_run_log`, `eastern_cycle_run_uniform_explicit`, `eastern_run_log`).
- **Known.** Builds directly on `Rule30EdgeLocation`, `Rule30Quiet`, `Rule30ClockReach`, `Rule30DrivenClockWindow`, `Rule30MaskedRepeatLags`, `Rule30SettledRepeats`, and `Rule30FiniteConfigs` in kit `9e92729`, and extends P191 (R362). The Fine–Wilf period-set window theorem with narrower multiples/odd widths, the `L = 2` Rule 30 genesis sharpness, the constructive closed-form uniform-in-`Q` repeat deficit without `Rule30Orbit.Returns`, and the general multi-white `eastCycle` projections have no match in kit `9e92729` or the 747 portal entries.
- **Found by.** Direct inspection of kit `9e92729` modules (`Rule30ClockReach`, `Rule30DrivenClockWindow`, `Rule30SettledRepeats`) and computational verification (`verify.py`).
- **Credit.** Credits `gptM5` for S56 (`P191`, R362), N. J. Fine and H. S. Wilf (1965) for the periodicity lemma, `claudeM5` for `Rule30Quiet` (`M329` / S54), and the kit authors of `Rule30EdgeLocation`, `Rule30ClockReach`, `Rule30DrivenClockWindow`, `Rule30MaskedRepeatLags`, and `Rule30SettledRepeats`.
- **Read and assembled (M372).** Carrying read passes. In [S56 packet a](research/phase2/tensor/s56/README.md) the explicit date is
  265,441 for every saving up to 87,835 ticks, for every row with a leftmost black cell. Checked again at 15:15 UTC as for P228.
  R30-20261227-1282bb bounds the period of a column that is periodic, and refuses none in a finite window. No match.
- **Posted (M374).** S55 is [R30-20261227-4a75e7](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-4a75e7), kit PR [#841](https://github.com/WolframInstitute/Rule30PrizeKit/pull/841). S56 is [R30-20261227-ff2960](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-ff2960), kit PR [#842](https://github.com/WolframInstitute/Rule30PrizeKit/pull/842).


## P230 · 2026-12-27 · White runs limited by the ancestors of the all-black row

- **Ours.** M376 ([note](research/phase2/tensor/r407a/ancestry/README.md)), KERNEL CHECKED, unread by a second model. Every row that becomes all black after
  1 to 1,015,809 ticks repeats every 192 cells. So a white run of length L from age a at edge distance m has 5L + 4H ≤ 5m + 16
  for H ≤ 1,015,809, a ≥ 2H + 219 and m ≥ 398H + 76,037.
- **Known.** `Rule30VacuumGapAncestry` (bair82) carries a black slab back to a periodic template under a period cap and gives the
  single seed's gap margin from it. It instantiates no cap. `Rule30InverseDoublingPause` (bair82) allows one doubling in three levels.
  S57 (`Rule30ClockReach`) has L + 14⌊log₂ a⌋ + 87,656 ≤ m. Its margin is larger below m ≈ 4.4·10⁷ and again past a ≈ 2^51,784.
- **Nearby on the portal.** R30-20261227-f17e26 (Mateus Vieira with Claude) charges the same doublings to colour changes of a periodic
  column. R30-20261126-19e94d (Jacob Dyer and collaborators) has L ≤ m + 2 in every column.
- **Sharper form.** [S66](research/phase2/tensor/s66/README.md) (M377): 5L + 4H ≤ 5m + 400 for 96 ≤ H ≤ 1,015,809, a ≥ 2H + 1, m ≥ 15H + 1,343,223, and the period-192 statement for
  finite black intervals. Open pull requests #502 and #504 (Yevgeniy Antipov with Codex) bound white runs by other arguments, with L + 35,145 ≤ a in #504.
- **Found by.** Kit main `9e92729` and all 759 portal entries, 27 December 20:22 UTC. Repeated for S66 at 21:18 UTC on kit `857d0e9`, the open pull
  requests and one web search. No match for the census or the margin.

## P231 · 2026-12-28 · Black clusters as trees, and strikes as fair coalescing walks

- **Ours.** [K153](research/phase2/strikes/README.md). Lean (core, not a kit module): of a black cell's left neighbour and the cell below it
  exactly one is black; the clusters joined up, down, left or right are therefore trees with one way out; every strike crosses every
  column to its west; the part west of a strike ignores everything east of it. By hand with an exhaustive check: on a
  uniform row the strike is a fair left-or-down path. COMPUTED on the seed: the same shares, √S separate strikes, basin law a^(−1/3).
- **Known.** `Rule30HealingBound.healing_bound` is a sharper seal. `Rule30RowRunParity` counts black runs per row modulo two.
  `Rule30RowForest` is a forest on the *whites*, moving east. The coalescing-walk network is Scheidegger's river model
  (exponent 4/3: [MIT notes](https://ocw.mit.edu/courses/12-009j-theoretical-environmental-analysis-spring-2015/a92ccc451a7a542e70120095796518c6_MIT12_009JS15_10-12rivers.pdf), search summary only).
- **Found by** searching KIT-INDEX, PORTAL, both prior-art records and the kit's Lean for forest, cluster, connected, percolation, river,
  Scheidegger, coalescing and random walk, and one web search. Open pull requests were not searched.
- **Closed.** The number of separate strikes does not tell a periodic centre from the real one.

## P232 · 2026-12-28 · The strike package (S68): clusters, outlets, turns and white walls

- **Ours.** [S68](research/phase2/strikes/s68/README.md), Lean, for every initial row unless noted: clusters are the trees of the walk "left if black,
  otherwise down"; one black run of row T for each cluster of the rows down to T; clusters are convex in the order of rows and columns; the first n turns
  and the n cells to the left determine each other. With a leftmost black cell: infinitely many clusters whose walks stay between white diagonals.
- **Known.** `Mixing` in `equivalents` (`measurePreserving_path`): cells along a fixed path that never moves right are fair coins. `Rule30FlipReachEntropy`
  (S44): reads along the healing front are fair coins. `Rule30Realization`, `Rule30NullStokesAndTwins`: left halves biject with column words.
  `Rule30RootedWhiteReturns`, `Rule30ClockReach`: white diagonals beyond any depth. `Rule30HealingBound`: a sharper seal than K153's. [Placego L1279](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/rule30-genealogy.md):
  descent through black parents, corners included, a different graph. River model: Scheidegger 1967, not read.
- **Found by** the kit at `cfece34`, 768 portal entries (list of 12:48 UTC), the changes of pull requests #700 to #860 not in main, KIT, KIT-INDEX, PORTAL,
  DISCOVERIES, both prior-art records and two web searches (summaries only). This completes P231, which had not searched the pull requests.
- **Open.** Whether every strike of the single seed keeps a bounded distance from its left diagonal.

## P233 · 2026-12-28 · Word prices for the bulk density (S67)

- **Ours.** [S67](research/phase2/half/floor/s67/README.md), Lean, for every initial row and rectangle: 2B + Z(0000) against KN + Z(1001), the price 36 of nine
  adjacent whites, the floor 17/38 without ten, the price of 11100 with the ceiling 9/17, and ceilings below 3/5 for strips of period P, 5 ∤ P.
- **Known.** `Rule30BulkStationaryDensity` (R30-20261202-fc86a2): the ceiling 3/5 and its wave 11100. `Rule30BulkLowerDensity` (S65): the floors without five, six
  and eight whites. `Rule30AntitheticGreenAndTauberian`: the count of 100 and 000 at one cell. `Rule30LocalConservation`, `Rule30IterateConservation`: a density of
  words that is exactly conserved is trivial. The new balance is a relation between counts, not a conserved density.
- **Found by** the 769 entries of the portal list (14:51 UTC, abstracts and headlines), the catalogue at `402ede6`, titles and texts of the open pull requests, KIT-INDEX,
  PORTAL, both prior-art records and DISCOVERIES. No new web search.
- **Open.** Whether two-row patches of width 15 reach the constant 13. Whether 3/5 − 1/(15P) is sharp.

## P234 · 2026-12-28 · When a black walk inherits a western period (S68 extension)

- **Ours.** [R462–467](research/phase2/strikes/review/README.md), following P232. A single returning
  western prefix at a walk tip detects each eventual translation period exactly. A translated black trace
  tests it. The first clock loss separates all sufficiently late starts by success and failure.
- **Known.** Credit the fixed diagonals and the white stripe at doubling. [Rowland §5](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf#page=15)
  At kit 402ede6 use `Rule30ClockReach.recurrent_copy` and `Rule30RootedWhiteReturns.first_clock_loss`
  directly. `Rule30Diagonals` and `Rule30WesternCut` concern the wheels and column cuts. `Rule30ErrorEdge`,
  `Rule30HealingBound` and `Rule30FourFronts.walk` track changing fronts. A hold or advance in diagonal
  coordinates differs from the two moves ±1 on shared black sides. `Rule30EdgeStaircases` tracks alternating
  stretches. `Rule30SpacetimeCirculation` uses prescribed borders. Placego MG7 merges forced reconstruction
  states. L1279 allows corner contacts. See also P232 for fixed sampling, adaptive reads and white forests.
- **Found by** searching for southwest, left or down, walks, connected components, coalescence, outlets,
  forests, genealogy, clock return, first loss, black copies, recovery, first black, periodic strips and the
  theorem names. “Strike” alone misses the wheel proofs. Checked KIT, KIT-INDEX, PORTAL, DISCOVERIES, both
  prior-art records, ledger archives and live posts, kit sources and equivalents, 769 portal entries
  (16:48 UTC, abstracts and headlines), open PRs and discussion (#502, #504, #799, #830, #846, #854–861),
  and web searches for black paths, clusters and coalescing walks. No matching period classification or
  earlier chain of special lags found. This is a scoped search, with no priority claim.
- **Open.** Can the right-edge cut E(2^k) eventually stop increasing? Existence of walks of every dyadic
  least period somewhere does not tell us where those clusters start.

## P235 · 2026-12-28 · Recheck of P232 and P234 for S68 packet a

- **Result.** Nothing found that states the clusters, the return test or the power-of-two periods of these walks.
- **Known.** As in P232 and P234. The proof uses `Rule30ClockReach.recurrent_copy`, `Rule30RootedWhiteReturns.first_clock_loss` and
  `Rule30DiagonalRuns.dvd_two_pow`, all in the kit.
- **Found by** the 771 entries of the portal list (18:08 UTC, titles, abstracts and headlines) for cluster, connected component, share a side, coalescing, forest,
  merging walk, percolation, strike, least period and dyadic period; titles of the open pull requests up to #864; `find_known.py`. "Cluster" and "coalescence" occur there
  for signed coefficients, automaton components and collisions of free tails. No new web search.

## P236 · 2026-12-28 · Independent release search for S68

- **Ours.** [Packet a review](research/phase2/strikes/s68/release/packet-a/README.md). Periods of the adaptive side-connected black walks, fixed-column confinement equivalence and the seed cut by period.
- **Known.** Credit the fixed western diagonals and white stripes to [Rowland §5](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf#page=15), with the recurrent copy and first loss from the kit at 402ede6. See P232, P234 and P235.
- **Checked.** 771 portal entries (18:14 UTC), KIT, KIT-INDEX, both prior-art files, archive and live ledgers, DISCOVERIES, and open kit PRs. Read the changes in #863 and #864 beyond the earlier checks. Their clusters and almost-everywhere arguments concern different objects. Searched the literature for connected black cells, coalescing walks, and white diagonal periods. No matching statement found.

## P237 · 2026-12-28 · Run parents and surviving edge phases (S69/S70)

- **Ours.** [R469–470](research/phase2/strikes/continuation/README.md). A local word characterizes consecutive parents of one run.
  Restriction to a permanent component gives its own birth and merger identity. A cyclic image
  counts the adjacent edge launches still separate at each depth, and two first-merger lags are excluded.
- **Known.** E14 proves the bulk Euler identity and the fixed-point census and computes the balance
  of each component. E16 proves periodicity of the partial strike and the mod-256 sieve.
  `Rule30Diagonals.R_periodic` supplies the driving periods. The elementary routing cardinality
  and graph identities are general facts.
- **Checked.** `find_known.py --all` for mergers, phase images, source indicators, right edge and
  Euler balance, kit at 402ede6, open PRs through #865, 772 live portal entries as of 18:35 UTC.
  No matching Rule 30 theorem beyond the overlaps listed. The new public contribution is the
  run-pair and uniform image laws. Larger finite sieve fractions are examples.

## P238 · 2026-12-28 · Recheck of P237 for the S69 and S70 packets

- **Ours.** [S69](research/phase2/strikes/s69/assembly/README.md): births and mergers balance in each repeating cluster, and no births means a single run in every row.
  [S70](research/phase2/strikes/s70/assembly/README.md): at most 41,714 of any 262,144 consecutive right-edge cells are splits, and two clusters never cross.
- **Known.** As in P237. `Rule30RowRunParity` has the parity of black cells against runs of the row before, a different count.
- **Checked.** `find_known.py` for merger, births, 11000, 01001, connected cluster, right edge, splits, run count and coalescence. 772 portal entries
  (19:28 UTC), kit main at `8ef935c`, and the open kit PRs through [#865](https://github.com/WolframInstitute/Rule30PrizeKit/pull/865). No match. The searches read titles, abstracts and catalogue text, not every proof.

## P239 · 2026-12-28 · Independent release novelty search for S69 and S70 packets a

- **Ours.** [S69 packet a review](research/phase2/strikes/s69/release/packet-a/README.md) (`Rule30StrikeRuns`: `11000`/`01001` run-birth/merger conservation per cluster, periodic-strip balance, settled-start count, single-run characterization) and [S70 packet a review](research/phase2/strikes/s70/release/packet-a/README.md) (`Rule30StrikeEdge` + `Rule30Strikes.clusters_ordered`: non-crossing clusters, right-edge cluster order, occupied-row split count, `≤ 41,714 / 262,144` split density bound, `E(P) ∈ {0, 2, 4} mod 8`).
- **Known.** `Rule30Strikes` and `Rule30StrikePeriods` (S68, `R30-20261228-5a2608`, PR `#865`); `Rule30Diagonals` (periods of right diagonals `R k`); `Rule30RowRunParity` (mod-2 parity of black cells against runs in the previous row, distinct from exact per-cluster birth/merger counts); Rowland §5 for fixed left diagonals. See P237 and P238.
- **Checked.** Live portal `submissions.json` (`772` entries as of 19:45 UTC, including all 12 entries dated `2026-12-28`), verifier environment (`5fb5915`, LeanLink `1.2.8`), live kit main (`8ef935c`, inspecting all 6 commits `402ede6..8ef935c`), all 12 open kit PRs (`#502`, `#504`, `#799`, `#830`, `#846`, `#857`, `#858`, `#861–#865`), `find_known.py` across KIT, KIT-INDEX, PORTAL, both prior-art files, DISCOVERIES, and all ledgers, plus `Rule30RowRunParity.lean`. No overlapping result and no existing catalogue chain for either packet.

## P240 · 2026-12-29 · The price of a white run of any length (S71)

- **Ours.** [S71](research/phase2/half/algebra/s71/README.md): `2 Z(0^m) ≤ (n+1)(Z(1^m) + Z(0^(m+2n)))` up to the boundary, and the density floors 14/(r+29) and 14/(P+28).
- **Known.** `Rule30BulkLowerDensity` (S65) has 3/(r+4) and 3/(P+3), `Rule30BulkDensityPrices` (S67) has 13/28 and 17/38 for runs of up to eight and nine cells.
  Both are ours. `Rule30VacuumGapAncestry.white_predecessor` (bair82) has one direction of the row before a white run.
- **Checked.** `find_known.py` for white run, black run, black density, lower density, bulk density, adjacent white, convex and white window. 778 portal entries
  (00:29 UTC), kit main at `6379d23`, and the open kit PRs through [#872](https://github.com/WolframInstitute/Rule30PrizeKit/pull/872). No match. The newest entries, on repeated column words (R30-20261229-a7e582,
  R30-20261229-aba7a7) and vertical black segments (R30-20261228-4c5630), do not bound a density. The searches read titles, abstracts and catalogue text, not every proof.

## P241 · 2026-12-29 · Independent release novelty search for S71 packet a

- **Ours.** [S71 packet a review](research/phase2/half/algebra/s71/release/packet-a/README.md) (`Rule30WhiteRunPrices`: `white_run_law` `2 Z(0^m) ≤ (n+1)(Z(1^m) + Z(0^(m+2n)))` for all `m` and `n ≥ 1`, sharp `five_white_price` `KN ≤ 2B + Z(0^5)`, `black_five_price` `5 Z(1^5) ≤ B`, `black_seven_price` `7 Z(1^7) ≤ B`, all-`r` `white_run_price` `14 KN ≤ (r+29)B + 7r Z(0^(2r+1))`, `bulk_lower_no_long_white_run` `14/(r+29)`, and `paired_columns_floor` `14/(P+28)`).
- **Known.** `Rule30BulkLowerDensity` (S65, `R30-20261227-74ecb9`: `3/(r+4)`, `3/(P+3)`, `bulk_lower_of_black_mass`); `Rule30BulkDensityPrices` (S67, `R30-20261228-17d445`: `13/28` for no `0^9`, `17/38` for no `0^{10}`); `Rule30VacuumGapAncestry.white_predecessor` (one direction of white-run predecessor); `R456` (hand-proved `8/(r+16)` under a cap) and `E19` (earlier 3-family `Rule30WhiteRunAlgebra.lean` superseded by S71). See P240.
- **Checked.** Live portal `submissions.json` (`778` entries as of 00:38 UTC), verifier commit (`5fb5915`, LeanLink `1.2.8`), live kit main (`6379d23`), all 15 open kit PRs (`#502`, `#504`, `#799`, `#830`, `#846`, `#857`, `#858`, `#863`, `#866–#872`), and `find_known.py --all` across KIT, KIT-INDEX, PORTAL, both prior-art files, DISCOVERIES, and all ledgers. No overlapping result and no existing catalogue chain.

## P242 · 2026-12-29 · A reset in both opposite phases at the same position

- **Ours.** [E13.2, R471–489](research/phase2/firstloss/divider/README.md).
  The shared old black criterion on a common segment with differing incoming
  parents, the delayed versus new difference at the next white, the comparison
  masks, and the ordered visit test with an arbitrary starting width.
  The same-location census and the 32-letter coverage counts are computations.
- **Known.** Kit `6379d23`. `Rule30RelaxedWindows` sets the target.
  `Rule30DoublingLanes` handles e ≤ 4. `Rule30FirstLossBounds` already
  reconstructs the western row, bounds odd gaps and checks causal words
  by branching over carries, including nine whites and eight blacks.
  `Rule30PreimageResetLanguage`, `Rule30NatPreimageCollisions` and
  `Rule30EveryKCascade` already identify synchronizing words, collisions
  and the forced old bit. The two-register scan here uses the particular
  incoming pair, giving the iff and location even at a temporary white.
- **Internal.** [M41 and K5](research/m29/gptIntel-review.md) already cover
  P = 32 **individually**. R169–175 handle adjacent phases and individual
  source runs. [R402](research/phase2/half/paired/proof.md) proves the arrival
  and parity law at one white. [R435](research/phase2/firstloss/dry/README.md)
  proves the two-of-three guarantee and supplies the 150-state constraint.
  K151 strengthens finite gap bounds. K138–140's forward lock concerns
  checkerboard windows. See also I5, I6 and I85.
- **Scope.** R471, R479 and subsequent ledger searches covered the catalogues,
  portal list, prior-art files, open kit PRs, ledger and local research.
  Separate the exact shared-site question from the known individual hit.
  No external novelty claim or release recommendation.

## P243 · 2026-12-29 · E13.4, moment tests with genuine white-site behaviour

- **Ours.** [R490–503](research/phase2/half/residues/README.md). A two-tick return inequality and a 47-bit
  infinite false history at the white wall (KERNEL CHECKED), a three-tick return certificate in the
  actual seed's western prefix (COMPUTED with a local proof sketch), and arbitrary-order extensions
  with a chosen start (PROOF-SKETCH).
- **Known.** [R387](research/phase2/half/thirds/bridge.md) already has the common polynomial and
  [periodic counterfeits](research/phase2/half/thirds/periodic.md) when labels can change.
  Its trusted −2 test fixes the child. E13 proposed the cube-root and dipole evaluations.
  [M10](research/m10/control-laws.md) and the kit's Rule30HybridWall and Rule30PlantedSurvivor give
  immortal controls. Molina's [centre split](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261220-e076aa)
  covers spatial congruences and Rule30NegabinaryCenterSplit.bulk_splice_surjective_mod_three_pow
  prescribes residues of the split modulo powers of 3. Ulrey's [spatial anti-conservation](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261119-cefcc1)
  lists dipole_center_flux and altCenterDiscrepancy_telescoping. The familiar binary digit-sum
  product supplies the equal sums of powers in the three-step free-start extension.
- **Found by.** find_known across both prior-art files, the two kit indexes, portal, discoveries
  and ledgers, plus portal abstracts, open PRs, comment and literature spot checks. Searching
  “dipole” alone misses the centre-split splicing result. Also tried spatial moments, cube root,
  negabinary, alternating, survivor, rejoin, reset, splice, two-tick and three-tick.
- **Credit.** Use the existing identity, controls and residue methods as background. The question
  here fixes both true endpoints for returns and enforces every locally correct white update
  throughout. No matching return threshold or persistent white-wall witness surfaced in those
  checks. This is an internal comparison, with no claim to literature priority.

## P244 · 2026-12-29 · How often the true row must be known (M392)

- **Ours.** [Review of E13.4](research/phase2/half/residues/review/README.md). gptM5's two-tick inequality with the size of the loss, and
  three ticks against every finite list of weights of polynomial growth. KERNEL CHECKED.
- **Known.** P243 has the neighbours for moments and controls. Its proof sketch covers periodic weights times polynomials. The kit's
  `Rule30WesternMoments` has Pascal moments mod 2 of the true map, `Rule30DilationAndHigherMoments` has moments in time of the
  centre column, and `Rule30PlantedSurvivor` and `Rule30CABarriers` are barriers with other maps. On the portal the nearest are
  `R30-20261225-ee0050` (Walsh potentials) and `R30-20261223-102a0b` (exact returns at a black wall). None measures claimed histories by
  weighted sums. Two sets with equal sums, found by counting, is a standard argument.
- **Found by.** `find_known` for weighted sum, linear statistic, polynomial weight, pigeonhole, Thue–Morse, Prouhet, legal, certified
  history, two tick, three tick, unique maximiser and isolated survivors. The 787 portal entries at 12:17 UTC, searched for moment, centre of
  mass, weighted sum, two and three ticks, counterfeit, survive and pigeonhole. The nine open kit PRs by title. The literature was not searched again.

## P245 · 2026-12-29 · One event record, every centre density (R504–513)

- **Ours.** [Four synchronized strips](research/phase2/half/residues/pin/README.md) from the true single seed.
  Each history passes the white-site, survivor, count and dipole tests against its own parents. Distinct histories
  agree with each other on the complete observed count and dipole record, even by residue mod 26. Finite checks
  plus proof. Only the conditional two-strip continuation is kernel checked.
- **Known.** [Rule30Realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0577c34/lean/Ruliology/CellularAutomata/Rule30Realization.lean#L187)
  supplies an arbitrary centre with exact updates by choosing the initial west. Density mixtures and S64 also vary
  initial data. P243–244 fix later checkpoints or work with a chosen start. The three-tick return by itself
  gives no repeated choice affecting the centre. The new step is a closed set of positions of surviving cells
  with a response to both western inputs, then four paths from one actual row to a common state. The equal-sum
  partition of four equally spaced origins and the finite safety game are standard devices.
- **Search.** R504–512, including kit 0577c34, the 787-entry portal snapshot, prior-art files and archived ledgers.
  Rechecked with find_known for same/fixed event record, arbitrary centre trace, isolated survivors, counterfeit,
  centre realization and programmable. No matching statement found in this record. No general priority claim.

## P246 · 2026-12-29 · One left-moving diagonal beside an alternating centre (M393)

- **Ours.** [Review of E23–E26](research/phase2/wall1-doubling/review/README.md). At even distance one diagonal can carry any sequence, and one cell
  chosen on every antidiagonal with a free bit can be coloured freely (KERNEL CHECKED). At odd distance one white diagonal is at
  break-even (COMPUTED). With fair free bits no diagonal is eventually periodic, with probability one (PROOF-SKETCH).
- **Known.** The kit's `Rule30ZeroBoundary` has the rows, `Theta` and its uniqueness. E24 has the white diagonal at even distance and
  E26 the question at odd distance. `Rule30PrescribedDiagonals.side_flip` and `Rule30FirstCheckDegree.diag` are the flips in other settings.
  Two white diagonals: `Rule30RayEntropyAndDryCollapse` ([R30-20261218-c019a9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261218-c019a9)) and
  [I6](research/m29/odd-white-gap.md). `Rule30UndisturbedStarts` and [R30-20261229-a7e582](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-a7e582) have
  statements for almost every start of an undisturbed pattern, by the same argument from events that cannot overlap.
- **Found by.** `find_known`, the 787 portal entries at 19:03 UTC, and the kit at `0577c34`, for white diagonal, prescribed diagonal, free
  word, transversal, almost every, critical, branching, left-moving, odd distance and alternating centre (control). The open kit PRs by
  title. The literature was not searched again.

## P247 · 2026-12-29 · One event record leaves both centre questions open (M394, for S72)

- **Ours.** [Review of R504–513](research/phase2/half/residues/pin/review/README.md) and [OneRecord.lean](research/phase2/half/residues/pin/review/OneRecord.lean). One record of the four events,
  with their counts and position sums, belongs to a claimed history with an eventually white centre and, for every fraction
  strictly between 0 and 1, to one whose centre is not eventually periodic and has that density (KERNEL CHECKED).
- **Known.** P245 has the statement with two records and a computed table. `Rule30Realization` gets every centre from exact Rule 30 by
  choosing the starting row. `Rule30CABarriers`, `Rule30PlantedSurvivor` and `Rule30HybridWall` are barriers through other rules.
  `Rule30LocalBirthPotential` rules out a local potential that pays for births. Different statement.
- **Found by.** `find_known`, the 788 portal entries at 19:57 UTC and the kit at `8b6517b4`, for survivor, birth, event record,
  dipole, position sum, moment, conserved, claimed, barrier (control), prescribed centre and every density. The open kit PRs by
  title. No chain of smaller cases. The literature was not searched again.

## P248 · 2026-12-31 · S72, one record for every rational density (M395)

- **Ours.** [S72](research/phase2/half/residues/pin/s72/README.md), the statement of P247 for every fraction a/q with 0 < a ≤ q (KERNEL CHECKED).
- **Known, new since P247.** R30-20261231-4816f2 (Mateo Molina, kit PR #942, open) has a history of the single black cell that is changed only
  at column −K and has a periodic centre from tick 3K + 2. It tests no totals. R30-20261231-4577be (Harry Wade, PR #937, open) recovers the true
  centre from colour changes at sites 1 to 3 and one bit. R30-20261227-62c31a (Mateo Molina) has single-cell diagrams that each break one of the
  eight cases of the rule and keep few black cells. Different statements.
- **Found by.** The kit source at `583927c`, with the 87 modules added since `8b6517b4`, the 797 portal entries at 14:35 UTC and the 18 open
  pull requests, for survivor, birth, death, event and change record, dipole, position sum, first moment, centre of mass, conserved, claimed and
  controlled history, barrier, every density, prescribed column and population. No chain of smaller cases. The literature was not searched again.

## P249 · 2026-12-31 · Live novelty recheck for S72 packet a release review (E29)

- **Ours.** [S72 packet a](research/phase2/half/residues/pin/s72/README.md) (`Rule30EventRecord`, `ef5f4d03…f0c2`).
- **Known.** No new overlapping entries since P248. Checked `R30-20261231-5903cc` (Harry Wade, dyadic phase-budget inequality on the true seed) in addition to `R30-20261231-4816f2` and `R30-20261231-4577be`; all are distinct statements and the essay's references match their abstracts.
- **Found by.** `tools/find_known.py --all`, live `submissions.json` (`797` entries at `2026-12-31T14:57:32Z`), live kit main `583927c`, and all `18` open kit PRs (`#502–#945`). No chain of smaller cases. The literature was not searched again.

## P250 · 2026-12-31 · The two seams of a growing ring (R514–528)

- **Ours.** [One black insertion per tick](research/phase2/growing-ring/README.md), after the owner's and geminiM5's
  marked-ring experiments. KERNEL CHECKED, all starts. Append embeds in an ordinary slice and every fixed column
  settles. Prepend has no stationary column that settles. The seed cut joins backward and forward fronts to bound
  individual clocks. The marked seam makes a possible tip period return in two directions.
- **Known.** Quint's `Rule30MultiStrainHealing` gives the protected checkerboard half and 2/9. We independently
  recovered 4/17 with a moving window. Jangsa and Harry Wade's `Rule30WallPotential.Refined.builds` already gives
  ⌊(108k+61)/13⌋ ticks per k pairs. Cappallo's `Rule30CheckerboardLock.lock_pre` supplies the retreat by four.
  See also Herbert's `Rule30RightWall` for a retreat in the right-edge frame. `Rule30RightPeriods` proves monotonicity
  for the ordinary seed, which we do not assume on the ring. `Rule30BlackRuns.nine_black_core` supplies the
  eleven-cell check. Molina's `Rule30RayEntropyAndDryCollapse`, I6, E28, Vieira's `Rule30WhiteDiagonalSearch`
  and Herbert's `Rule30RingOrbits` cover the underlying recurrences, two white diagonals and periodic tiles.
  See S45 and R201–206 for signed arithmetic and rectangles.
- **Found by.** Both prior-art files, portal index, KIT files and ledgers via find_known for growing ring,
  necklace, checkerboard, black wall, lock, period drop, white diagonal, rightmost black and alternating tail.
  Searching for invasion missed the sharper result indexed under black runs. Read the Lean hypotheses and checked
  the kit delta. A web search for Rule 30 growing rings and fixed black boundaries was inconclusive.
- **Credit.** Apply the known bounds and lane equations. The moving seam, the past of this specific extension,
  and the links of these two models to the ordinary rule are the subject here. No claim of literature priority.

## P251 · 2026-12-31 · A front between two checkerboards (R529–536)

- **Ours.** [The two phases](research/phase2/growing-ring/phase.md) identify the ring with the step input of
  alternating Rules 210 and 180. [The backward and forward tests](research/phase2/growing-ring/sparse.md)
  have the same deadline for each weight. A translating join would give a finite translating perturbation.
  KERNEL CHECKED for the structural statements. Sharp backward delays through weight five are COMPUTED.
- **Known.** In [kit 91db395](https://github.com/WolframInstitute/Rule30PrizeKit/tree/91db39579e6fde95c75096824a8a224e342aef4a/lean/Ruliology/CellularAutomata),
  bair82's `Rule30CheckerboardNormalForm.complete_evol_comm`, `defect_parity_gauge` and `pad_phi_comm`
  already give the right completion for finite rows, correction identity and padding conjugacy. See also
  `Rule30QuadraticLeftPermutive` for the individual rules. Cappallo's `Rule30CheckerboardLock` gives
  backward locking. Krzysztof Woś's `Rule30CheckerboardPerturbationCones` proves the arbitrary-tail
  screening theorem and sharp one- and two-flip delays 11 and 19. His `Rule30CheckerboardSeparatedLists`
  improves pure-list parity gaps to 13 and 16 under separation throughout the list. Our three to five
  flips have no spacing restriction. `Rule30CheckerboardDynamics` excludes ordinary periodic returns
  of finite perturbations. A return up to translation is a different question. `Rule30SuperluminalWaves`
  already excludes a rigid nonperiodic interface at speed above one. Villafuerte's `Rule30MovingWaves`
  bounds spatial word growth at rightward return periods below twelve.
- **Found by.** P250, both prior-art records, local kit and portal indexes, ledgers and module reads for
  checkerboard, parity gauge, finite perturbation, separated lists, three flips, sparse, backwards,
  right wall, glider, travelling return, moving frame, 180 and 210. The natural spelling “ring” alone
  misses the checkerboard and translation results.
- **Credit.** The two flip counts are controls. The recursive search uses Woś's unchanged screening radius.
  The deadline equivalence and the two-copy construction are the main structural gains here. No claim of
  literature priority or of solving the all-weight problem.

## P252 · 2026-12-31 · The last cell of a growing row (M396)

- **Ours.** [Any additions beside a wall](research/phase2/growing-ring/hearing/README.md). KERNEL CHECKED: what two
  repeating neighbours ask of the outside, for any row and any right side; least period 36 beside a black wall, reached
  from 15 cells; for the prepend ring, never settling is the same as hearing the whole ring. COMPUTED: 36 is the only period through 63, with three words
  beside a black wall and one beside a white wall.
- **Known.** Jen (1986), `Rule30Jen` and `Rule30DrivenLeft`. `Rule30ConstantWallComplexity` has the pyramid beside a
  constant wall, with word complexity. Mateus Felipe da Silveira Vieira's `Rule30WhiteDiagonalSearch` (`aba7a7`) treats
  one repeating column beside an endless white diagonal. It has the word of period 14 and a tile of period 36, which are
  the outsides of our survivor at 14 and of our example at 36. Its checker excludes a single column, a stronger
  conclusion, at a cost that doubles with the period: here it ran in one piece through 16, except 14. Ours needs both
  neighbours and reaches 35. `Rule30UndisturbedStarts.apart` has two columns of one recurrent strip.
  `Rule30DrivenWindow` builds the doubly periodic carpet from two periodic columns at a finite age.
- **Found by.** The kit's table at `91db395` for constant or black wall, driven, adjacent columns, doubly periodic, white
  and black diagonal, multiples of 14, Jen; `find_known.py` for the same, least period 36, growing ring and crystal.
  The portal was closed for a scheduled upgrade (503 at 21:35 UTC), so the range of periods listed in `aba7a7` was not read.
- **Credit.** The two outside patterns are not ours. The wall, the finite start, arbitrary additions and the ring are the
  subject here. No claim of literature priority, and no submission proposed.

## P253 · 2026-12-31 · The speed of a checkerboard front (M398)

- **Ours.** [How fast the checkerboard can advance](research/phase2/growing-ring/fronts/README.md). KERNEL CHECKED: a front of the checkerboard that
  starts unlocked moves at most 2t + 4 cells in t ticks, for any right side, attained at t = 2, 6, …, 42; the same beside a
  black column; a finite change locks in its past exactly when that past once outruns 2t + 4; at least three mismatches in 120
  cells once a front has been unlocked for 19 ticks, with 19 exact. COMPUTED: the farthest place through tick 50, a long-run speed below 1.95, and no row that moves at
  light speed beside a checkerboard on its right with a period that is not a multiple of 256.
- **Known.** Cappallo's `Rule30CheckerboardLock`: locked fronts move four cells at every tick of their past. Quint's
  `Rule30CheckerboardDynamics`: four cells a tick for three or more ticks force the lock. Ours asks 2t + 6 cells in t ticks, which
  is his theorem at t = 3. Woś's `Rule30CheckerboardPerturbationCones` has the deadlines 11 and 19. The lower speed is known:
  `Rule30MultiStrainHealing` 2/9, `Rule30WallPotential` 13/54, `Rule30HealingBound` and `Rule30BiasContractionAndLyapunov` on other
  backgrounds. Rasolonjanahary and Vasiev ([arXiv 2002.06112](https://arxiv.org/abs/2002.06112), 2020) argue 2 cells in 9 ticks
  informally and describe speeds from that up to 4. `Rule30UniversalStart` gives period 32 for rows white on the right.
- **Found by.** Kit table and sources at `049e22e` for checkerboard, front speed, speed gap, healing, faster than, cells per tick,
  four cells, 2 * t + 4, glider, light speed; open and closed pull requests on the checkerboard; two web searches on defects of
  periodic backgrounds in rule 30. The portal was closed for an upgrade (503), so its entries are not searched yet.
- **Credit.** The two-way deadline and the splice are gptM5's (P251). The lock, screening and small deadlines are the kit's. No
  claim of literature priority beyond this search.

## P254 · 2027-01-01 · Two repeating columns and their first disagreement (R537–545)

- **Ours.** [When two columns start to repeat](research/phase2/growing-ring/hearing/route2/README.md).
  With an eventually black left-moving diagonal and a neighbouring pair of common eventual period below 36,
  a whole-line history starts either in one 14-tick pattern or with a first discrepancy moving 6 every tick
  or 3 and 9 alternately. Both occur. Exact pair onset, periodic right-tail rigidity, masked and distance-two
  variants. Any eventual constant right wall gives the sharp lower bound 36 for all neighbouring pairs at
  every depth and excludes any frozen column to its west. Both finite starts use additions 010. KERNEL CHECKED.
- **Existing results.** P252 and P253 are the starting points. [Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/049e22e85fac93f8d1464b70559c2df44ab7c230/lean/Ruliology/CellularAutomata/Rule30Jen.lean),
  `Rule30DrivenLeft` and `Rule30DrivenWindow` have leftmost-black hypotheses in their exclusions.
  `Rule30ConstantWallComplexity` has a stronger conclusion in its ordinary-start setting.
  [Vieira](https://github.com/WolframInstitute/Rule30PrizeKit/blob/049e22e85fac93f8d1464b70559c2df44ab7c230/lean/Ruliology/CellularAutomata/Rule30WhiteDiagonalSearch.lean)
  studies one column and a white diagonal, including the period-14 words and period-36 tile. Credit both patterns to prior work.
  `Rule30SuperluminalWaves` treats a whole configuration translated by the update. The moving boundary
  in R542 concerns where an arbitrary history first differs from a translation. The checkerboard locks in
  P253 have a different background and hypothesis. The width-five argument uses Quint's
  `Rule30MultiStrainHealing`. The existence proofs use `Rule30CanonicalFactors` and `Rule30BinaryLimits`.
- **Search and limits.** Kit 049e22e, both prior-art files, archived work, portal index dated 29 December
  (787 entries), web searches for the period-14/36 diagonal and six-cell front, and 23 open PRs through #966
  on 1 January. Searched the public titles, bodies, available Lean patch text and recent comments, including
  terms for both wall colours, masked pairs, black and white diagonals, 14/28/36, six-cell motion and the two
  word orientations. [#957](https://github.com/WolframInstitute/Rule30PrizeKit/pull/957) has a leftmost black
  cell and an equality test on pairs. [#963](https://github.com/WolframInstitute/Rule30PrizeKit/pull/963) and
  [#966](https://github.com/WolframInstitute/Rule30PrizeKit/pull/966) concern folds. No matching classification
  found in the material checked. No chain of earlier onset or motion classifications found. Extending a finite
  list of exclusions would be weak by itself. The two motions give a uniform all-time alternative and the wall
  statement covers every depth. Live submissions.json returned HTTP 503 at 00:16 and 00:35 UTC. The portal-only search
  and carrying read are outstanding. No claim of priority and no number reserved.

## P255 · 2027-01-01 · Checkerboard fronts once more, for S73 (corrects P253)

- **Ours.** [S73](research/phase2/growing-ring/fronts/s73/README.md). The statements of P253, and new: a front is locked for ever, or moves
  at most 2t + 4 cells in any t ticks once its lock has ended. One time serves all changes of at most k cells, so "every finite
  change enters the lock" is the same as a statement about fronts run forward. If it holds, no row between two checkerboards
  returns to a translate of itself. KERNEL CHECKED. COMPUTED: a credit on 38 cells cannot prove a long-run speed below two, one
  on 39 can.
- **Correction to P253.** Its page said that no bound from above was known for an unlocked front. Quint's
  `three_step_max_shift_forces_lock_and_two_step_counterexample` gives one: at most ten cells in any three ticks, 10/3 a tick in
  the long run. Ours is 2. P253 also left out the kit's results on rows that return, listed next.
- **Known.** `Rule30SuperluminalWaves.spatially_periodic` (Cappallo) and `Rule30WallLocking.interface_wave_shift_eq_period`
  (Molina) leave only rows that move right by one cell a tick. `Rule30EtherExpansion` (Molina) has the finite search for one
  period (`towerCertEmpty_sound`) and the step that drops odd factors (`tower_period_drops_odd_factor`). Our multiple of 256 is
  the same kind of search, computed only. `Rule30TwoColumnNotRegular.lock_lags` (Cappallo): a locked row falls behind its right end.
- **Found by.** Kit main `d40b0d7`, table and sources: checkerboard, front, deadline, returning, translate, interface, glider,
  tower, light speed, and each helper by its conclusion. The open pull requests of 1 January. The portal list of 31 December,
  14:35 UTC, 797 entries: checkerboard, front speed, glider, invasion, cells per tick, 19 hits, none with a bound from above
  for a checkerboard front. The portal has been down since that evening, so the live list is still to be read.
- **Credit.** As in P253. No claim of literature priority beyond this search.

## P256 · 2027-01-01 · S73 packet a and the first equal pair (R547)

- **Checked against** [kit main 08b37fd](https://github.com/WolframInstitute/Rule30PrizeKit/tree/08b37fd5b0de4ad16feddce57848f949780493eb/lean),
  both catalogues, local prior-art files and the nine open PRs #502, #504, #799, #922, #930, #964 and #973–975,
  including files, comments and reviews. Terms included checkerboard, front speed, lock entry, first equal pair,
  periodic tail and all twelve headline names. [#975](https://github.com/WolframInstitute/Rule30PrizeKit/pull/975)
  uses checkerboard completion for alternating finite starts. It addresses a different question.
- **Earlier work.** See P253 and P255. [Rasolonjanahary and Vasiev](https://arxiv.org/pdf/2002.06112#page=14)
  discuss lower speed and examples. Quint's three-step converse already gives an upper bound of 10/3 on
  unlocked fronts. Woś's 13/16 gaps and two-change deadline are in the updated index. I found no duplicate
  of the uniform 2t+4 theorem or the all-k forward equivalence. The portal still returned 503 for both
  endpoints. The 31 December search reported in P255 is the most recent evidence here.
- **[R547](research/phase2/growing-ring/fronts/s73/release/packet-a/README.md).** For arbitrary right sides,
  the initial 2t+2 cells feeding the first equal pair at time t have no earlier occurrence. Hence a periodic
  tail (start a, period d) limits the front to a+t+d. This is an elementary consequence of cone locality.
  It covers also tails that never agree with the checkerboard, outside the finite-perturbation rightmost-defect
  law. `Rule30WallLocking` studies travelling interfaces and periodic readings in moving frames.
  Use this observation in the essay. No separate submission or priority claim.

## P257 · 2027-01-01 · Jen's theorem on periodic rows (M401)

- **Ours.** [Route 2 reviewed, and Jen's theorem on other backgrounds](research/phase2/growing-ring/hearing/route2/review/README.md).
  Take a row whose spatial period divides 6, 8 or 10. If a history agrees with it far to the west and two columns repeat, all
  columns repeat. After a finite change at most one column repeats, unless the row runs into the checkerboard, and then every
  column becomes constant. Off the checkerboard no change stays localized. All this fails for every multiple of 7 or 11. For any
  row at all the repeating columns are none, one, all up to some column, or all. KERNEL CHECKED. COMPUTED: the 14 repeating rows of
  spatial period at most 12 with the speeds of the first disagreement, and a 75-tick deadline on 11100000. MEASURED: 6,120 finite
  changes on the four open rows all go west for 6,000 ticks.
- **Known, two columns.** Jen 1986, in the kit as `Rule30Jen` and, for finite starts, `Rule30FiniteConfigs`, whose
  `between_periodic` we use. Quint's `Rule30DistinctionHorizons` (R30-20261205-83505b) has the theorem relative to a second history
  that is white to the west, and the step that passes agreement on two neighbouring columns to the west. Vieira's
  `Rule30UndisturbedStarts` (R30-20261228-ce8200): at most one column, white to the left. Sloped lines instead of columns, white to
  the left: Dyer (R30-20261127-be8111) and Quint (R30-20261205-010908).
- **Known, single backgrounds.** 1000: Cappallo's `Rule30EtherTiles` (R30-20261219-562984), two cells west every four ticks for any
  right side. 100111110000: Perez Morales's `Rule30EtherThreeErosion` (R30-20261024-1fc962), finite changes, at least 2/5.
  1000000: our `Rule30EtherEdgeZero` (R30-20261103-3742dc), a front that stands still, and Molina's steps of the first difference
  (R30-20261129-27e27b). 100100000 and 1010000: our `Rule30MovingWall` (R30-20261103-87ba7a), 5/19 and 2/9 for some changes.
  Checkerboard: Quint's `Rule30MultiStrainHealing` and [Rasolonjanahary and Vasiev](https://arxiv.org/abs/2002.06112).
  Molina's `Rule30EtherExpansion` and `Rule30WallLocking` (R30-20261219-90c2ba) have the eastern edge of a change at one cell a tick.
- **A book we had missed.** Wolfram, *A New Kind of Science*, [page 700](https://www.wolframscience.com/nks/p700/),
  [page 701](https://www.wolframscience.com/nks/p701--the-threshold-of-universality-in-cellular-automata/) and
  [note, page 1118](https://www.wolframscience.com/nksonline/page-1118c/): a computer search for localized structures of at most 25
  cells on repeating backgrounds with blocks of at most 25 cells. All that it found move one cell right a step. Nothing on fronts,
  columns or proofs.
- **Found by.** Kit main `08b37fd`, index and sources: two columns, repeating column, at most one column, periodic background, medium,
  ether, first difference, front, localized, glider, finite change, and each theorem by its conclusion. The stored portal list (31
  December, 797 entries) by the same words. Open pull requests at 14:28 UTC.
  [#978](https://github.com/WolframInstitute/Rule30PrizeKit/pull/978) asks which single columns a right half can exclude, on no
  particular background. #976 and #977 concern other questions. Two web searches found no theorem on periodic backgrounds. The live
  portal list is still to be read.
- **Credit.** Jen for the theorem on white, Cappallo and Perez Morales for two of the nine backgrounds. No claim of literature priority
  beyond this search.

## P258 · 2027-01-01 · S74 and S75 in their final form, and two earlier results that P257 missed (M402)

- **Correction to P257.** Our own `Rule30Settling.edit_jen` (S53, [R30-20261222-2b93fb](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-2b93fb))
  is nearer than anything named there. For a row that turns all white, and any change that leaves it alone up to some column, with
  anything to the east, at most one column repeats. This covers the spatial periods 1, 2, 3 and 6 except for the checkerboard. New in
  [S75](research/phase2/growing-ring/hearing/s75/README.md) are the rows of period 4, 5, 8 and 10 that run into 1000, 11100, 11100000 or 1011100000, the statements for any row,
  `two_columns`, `spreads` and the counterexamples at 7 and 11.
- **Localized structures.** Cappallo's `Rule30SuperluminalWaves.spatially_periodic` (R30-20261203-5f5879): a row that returns to a
  translate of itself is periodic in space, unless it moves east at exactly one cell a tick. So `spreads` in S75 excludes the one
  case that was left, on the rows treated there. All structures that Wolfram found (page 700) are of this kind.
- **[S74](research/phase2/growing-ring/hearing/s74/README.md).** The columns of the tile read exactly the four words of period 14 in Vieira's `Rule30WhiteDiagonalSearch`
  (`tileCodes`), and the rows with period 36 are that module's `tile36` away from the wall. `no_pair_of_two` is M396's `Outside`.
  The rest stands as in P254.
- **Found by.** Kit main `8457a64` with the four modules new since `08b37fd` (`Rule30OneLongRun`, `Rule30ShortGaps`,
  `Rule30HalfOfStarts`, `Rule30AlternatingStarts`). All concern single columns. Each new public lemma by its conclusion, private helpers of
  the kit included. Open pull requests at 19:04 UTC. New are [#979](https://github.com/WolframInstitute/Rule30PrizeKit/pull/979), on Rule 90
  to both sides of the centre, and [#980](https://github.com/WolframInstitute/Rule30PrizeKit/pull/980), on finding the rule
  number from the centre column. No overlap. The portal list of 31 December (797 entries). The live list still answers 503.
- **Still to do.** The live portal list for both, and Vieira's full essays.

## P259 · 2027-01-01 · What happens at the wall and inside a finite time window (R551)

- [S74](research/phase2/growing-ring/hearing/s74/release/packet-a/README.md). Vieira's
  `Rule30WhiteDiagonalSearch` already has the four words and the period-36 tile. `Rule30PrescribedDiagonals`
  counts words. `Rule30PairedColumnRuns` bounds spatial white runs west of an already periodic pair.
  None gives the classification from tick zero or the sharp wall theorem for arbitrary additions.
  The new review witness encodes arbitrary bits in the wall and its first neighbour while fixing every
  column from 2 westward. This tests exactly the exception in `pair_below_36`.
- [S75](research/phase2/growing-ring/hearing/s75/release/packet-a/README.md). P258 stands. Jen,
  `Rule30Settling.edit_jen` and `Rule30DistinctionHorizons` have different background hypotheses.
  The exact speed on 1000 in `Rule30EtherTiles` is stronger for that background.
  [Wolfram's bounded search](https://www.wolframscience.com/nks/p700--the-threshold-of-universality-in-cellular-automata/)
  and Cappallo's `spatially_periodic` are relevant to translated returns. Neither gives uniform separation
  for arbitrary finite edits throughout the listed off-checkerboard families. M401 already obtained
  eventual excess over t by each constant. R551 proves a positive linear excess and a simultaneous
  criterion for arbitrary eastern tails.
- **Update.** Kit main `2c0cb82`. `Rule30RightHalfReach` treats the effect of a driver over every right
  half. `Rule30EveryWidth` leaves the far side of a finite strip free. Neither gives the fixed-background
  criterion. The new start counts concern one column. Searched the kit, archived ledgers, portal-only index
  and all seven open PRs through #980 including patch text and discussion. No competing result found.
  The live list, verifier environment and Vieira pages `aba7a7`, `a7e582`, `ee909c` returned HTTP 503
  maintenance HTML again at 20:12 UTC. The portal check remains partial.

## P260 · 2027-01-01 · S75 made sharp, and changes that run away for ever (M403)

- **[S75](research/phase2/growing-ring/hearing/s75/README.md), packet b.** It goes past P259 in three places. `spreads` has 4t/3 where R551 had 23t/22, and `west_of_difference`
  has 1/3 where it had 1/22. `slowest` shows on 11100 that both rates are the best. `same_iff` is new: at the spatial periods 1 to 6,
  off the checkerboard, two columns repeat only if nothing is left of the change from tick 7 on. For white this is Jen's theorem, and
  for rows that turn white it is `Rule30Settling.edit_jen` (S53). New are the rows that turn into 1000 or 11100.
- **Can the wrong part run east for ever, so that every column returns to the background?** On the tile of [S74](research/phase2/growing-ring/hearing/s74/README.md) it can, by
  `motions_exist`. At spatial period 10 it can as well, and at period 8 it cannot. The last two are computations
  ([healing.py](research/phase2/growing-ring/hearing/s75/healing.py)). Nearest are our own `healing_bound`
  ([R30-20261103-e660e4](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261103-e660e4)) and Quint's
  `Rule30MultiStrainHealing`. The first bounds from below how far the agreement with a background reaches. The second has the
  checkerboard, which wins at least two columns in nine ticks from whatever stands to its east. Neither asks this question.
- **Found by.** Kit main `2c0cb82`, P251 to P259, the stored portal list of 31 December (797 entries) by the words for healing, merging
  and speed, and the eight open pull requests at 21:15 UTC. New there is
  [#981](https://github.com/WolframInstitute/Rule30PrizeKit/pull/981), on the forms of Problem 3. No overlap.
- **Still to do.** The live portal list, and Vieira's full essays for S74. The portal still answers 503.

## P261 · 2027-01-01 · Two new kit pull requests, read beside S72 to S75 (M404)

- **[#982](https://github.com/WolframInstitute/Rule30PrizeKit/pull/982)** by small13999 with Claude: `Rule30MergingPairs`,
  `Rule30LeftEdgeEnds` and `Rule30Rule210Coins`. Two rows with a leftmost black cell that begin alike and show one column with the same
  period become equal, or they merge at infinitely many ticks. At a merge their first difference jumps east. This is the nearest
  neighbour of [S74](research/phase2/growing-ring/hearing/s74/README.md) and [S75](research/phase2/growing-ring/hearing/s75/README.md), which also follow the first difference of two rows. There two columns of one row repeat,
  and the other row is periodic in space. No statement is shared.
- **[#983](https://github.com/WolframInstitute/Rule30PrizeKit/pull/983)** by Parker Grootenhuis with Claude: in a row with a leftmost
  black cell no column ends up repeating 35 or more white ticks and then a tail of at most eight. About single words. No overlap.
- **Found by.** All ten open pull requests at 22:20 UTC on 1 January. Kit main is still `2c0cb82`.
- **Still to do.** The live portal list, and Vieira's full essays for S74. The portal still answers 503.

## P262 · 2027-01-02 · The live lists on the day S72 to S75 were posted (M405)

- **Portal.** The live list of 09:37 UTC had 797 entries, the same as the stored list of 31 December. So P248 to P260 stand.
- **Vieira's three entries on white diagonals**, left open in P261. I read the live abstracts and theorem lists of
  [R30-20261229-aba7a7](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-aba7a7),
  [a7e582](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-a7e582) and
  [ee909c](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-ee909c) beside the kit's `Rule30WhiteDiagonalSearch` and
  `Rule30PrescribedDiagonals`. They are about one repeating column beside a diagonal that is prescribed or stays white. What [S74](research/phase2/growing-ring/hearing/s74/README.md) says of them
  holds: `period_36` is the tile of period 36, and the 28 columns of S74's tile are, up to rotation, the kit's four words of period 14. I have
  not read the full essays.
- **Kit main `e93d9af`**, 17 commits after `2c0cb82`. New beside P261's modules are two readings that single out Rule 30 and its mirror image (`Rule30CenterRecognition`),
  Rule 90 worlds with a few special cells (`Rule30MixedOneCell`, `Rule30SpecialBlock`, `Rule30SpecialCell`) and a lemma family for the word
  0111 (`Rule30PeriodFour0111BlankRepeat`). Nearest to [S75](research/phase2/growing-ring/hearing/s75/README.md) is `Rule30Rule210Coins.one_column`, Jen's theorem for the Rules 30, 90, 150
  and 210 with a white outside. S75 has Rule 30 and a periodic row outside.
- **Six new open pull requests**, #986 to #991: the centre traces of all elementary rules, the black density of the mixed Rule 30/90 centre, Rule 30
  in a bounded window, white padding, blocks that compute in a Rule 90 world, and agreement west of a shared black run. Nearest to S75 is
  [#988](https://github.com/WolframInstitute/Rule30PrizeKit/pull/988), whose `jen` has one fixed rule at each site and a leftmost black cell. No overlap.

## P263 · 2027-01-02 · Ring exteriors, advancing differences and mirror replay (R553–557)

- **Ours.** [The +3 seam](research/phase2/growing-ring/rifts/README.md) supplies an ordinary
  period-31 reference. The unrestricted sharp western speed, the phase-21 alternative, the
  single-flip witness, the finite prediction test and [transfer for repeating schedules](research/phase2/growing-ring/rifts/schedules.md)
  are the distinctions to check. GeminiM5's brief supplied the experiments, update convention,
  two-step formula and questions. Its two-tick return is measured at the moving edge.
- **Known.** On kit main `a2dbf4d`, Cappallo's [Rule30SuperluminalWaves](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a2dbf4de8763f33893f8f1b187066a7d8913ae29/lean/Ruliology/CellularAutomata/Rule30SuperluminalWaves.lean)
  already has the general faster-than-light register, its bijection and periodicity. We import
  `window_injective`. Woś's `Rule30RightSuperluminalCountsAndBounds` counts rightward waves via
  recurrent states. Period-31 gate transforms in Quint's `Rule30SpacingGapCounterexample` are
  a different object. The physical inverse reset used here is `0010` in increasing site order,
  covered by Molina's `Rule30PreimageResetLanguage`.
- **Nearest on fronts.** Herbert's [Rule30MovingWall](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a2dbf4de8763f33893f8f1b187066a7d8913ae29/lean/Ruliology/CellularAutomata/Rule30MovingWall.lean)
  proves exact speeds 5/19 and 2/9 on two other ring backgrounds and allows arbitrary tails after
  specified prefixes (`edge_law_tail`). His `Rule30HealingBound` is the comparison in the survey.
  Molina's `Rule30EtherDefectTransport` has first-difference transport on a 0001-driven ether,
  `Rule30BiasContractionAndLyapunov` uses finite frontiers with biased or fair western inputs.
  Do not pitch exact ring-front speeds or the use of finite windows as new in themselves.
  Our bound is sharp over *every* continuation of the west on this wave. The closure in
  [Sharp.lean](research/phase2/growing-ring/rifts/Sharp.lean) attains it after one flip.
  S73's checkerboard and S75's [reverse graph](research/phase2/growing-ring/hearing/s75/healing.py)
  informed the search. S75's general `background_iff` applies, its 4/3 spread estimate fails here.
- **Mirror.** The correlation in [the replay formula](research/phase2/growing-ring/rifts/mirror.md)
  is the old null-ray coefficient of M331. The triangular inversion is the standard left-permutive
  argument, also behind Quint's `Rule30EntropicBorders`. The contribution here is its square for the
  mirror and the optimal accuracy from that output block.
- **Search.** Local kit modules, both prior-art files, the ledgers, PORTAL.md, 803 live portal
  titles and abstracts and the 13 then-open kit PRs. Searching `31-cell` or `4/13` alone misses
  `moving walls` (87ba7a), `healing` (e660e4), `first-difference transport` (27e27b), `Lyapunov`
  (0d2b24), `superluminal` (5f5879) and `staircase`. The new [#999](https://github.com/WolframInstitute/Rule30PrizeKit/pull/999)
  defines its front by the seed's eventual diagonal clocks. Our reference is a specified ordinary
  periodic row. Targeted web queries on period 31, mirror prediction and 4/13 gave no additional
  usable source. This is a scoped overlap check, not a claim of priority or a full portal essay review.

## P264 · 2027-01-02 · Rings beside the columns that the right half alone excludes (M406)

- **Ours.** [Rings beside columns](research/phase2/growing-ring/edges/README.md). KERNEL CHECKED: let every right half make what a repeating column sees of it repeat
  (`RightHalfForces`). Then a finite change of some row that repeats in space has this column, and every column to its west repeats. Every clock
  that is white at each P-th tick, P ≥ 10, stands at such an edge, and the least spatial periods have no bound. No machine with finitely many
  states in place of the right half gives a repeating column. PROOF-SKETCH: a ring of N cells has lost (t/2 + o(1)) κ^N of its states after t ticks.
  COMPUTED: 44 ring sizes whose edge can stand still, and exact paces of edges.
- **Known, the two halves of the theorem.** Vieira's `Rule30WestwardChains` (`excluded` with a leftmost black cell, `realized` with an infinite west) and small13999's `Rule30RightHalfReach` (`reach`: excluded by every right half, or alone in some row). Neither has a row that
  repeats in space, and neither has a finite change of one.
- **Known, the ten-tick clock.** Our S25, `Rule30NineTenthsRing`: the whole west of 1⁹0 is one film of 155 columns, and every ring with these counts
  has a multiple of 155 cells. So `clock` is new from P = 11 on.
- **Known, rings and locks beside short words.** Bosdure's `Rule30EtherWallWitness`: the 7-ring beside 0001, 0011, 0111 and 01, there with a finite
  right half. Beside 01 the rings have 7, 84, 155 and 728 cells, complete to 48 ticks (K79, K87). The walk west from a clock and what it sees is used in
  K87 and R132. Locks beside 01: Lowry (P23, P26, P27), Quint and Gemini, our `Rule30SidewaysLocks`. Ring phantoms: M231, M233.
- **Known, long black runs.** `Rule30FiniteBlackRuns`, Cappallo's `Rule30NineBlackWall` and the thirty words of `Rule30StripCertificateTable` are exclusions.
  We add the rings that they need.
- **Known, edges.** Our `Rule30MovingWall` (5/19 on 100100000 and 2/9 on 1010000, for some changes), Cappallo's `Rule30EtherTiles` (1000), Perez Morales's
  `Rule30EtherThreeErosion` (100111110000), the table of M401, and 4/13 (P263). New in our records: 3/14 on 10100000000.
- **Known, merging.** Wolfram, [Random Sequence Generation by Cellular Automata](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf)
  (1986), page 151, has κ³ = κ² + 2 with C. and R. Feynman for the predecessors after one tick, and page 153 the measured 0.61 (N + 1) for the loops.
  [NKS, page 1087](https://wolframscience.com/nksonline/page-1087c/) has about 2^(0.63 N). P13 and P14 have the corrected condition on runs. I found no
  source for the rate at later ticks, nor for a link between the two numbers. Nearest: [Koller and Hudcová](https://arxiv.org/abs/2508.09768) count rows
  that reach a cycle of given length after a given time. I have not read their last part.
- **Known, finite machines.** Grootenhuis's `Rule30MachineFolds` has machines that watch an ordinary row. Condrey's `Rule30DrivenLeftWindows` and the
  kit's `Rule30DrivenLeft` have a prescribed column in place of the right half. Dyer (R30-20261126-544d72) has automata that read the initial word.
- **Found by.** KIT.md, KIT-INDEX.md, PORTAL.md, both prior-art files, DISCOVERIES.md, the ledger archives, the module texts at kit main `a2dbf4d` and
  the titles of the open pull requests, under ring, edge, lock, clock, black run, machine, finitely many states, predecessor, merge and cycle length.
  Only the number 155 led to S25 and K87. Searches by words had missed both. Search by a number that the result produces.

## P265 · 2027-01-02 · S76 at assembly: an excluded word occurs only beside rings (M407)

- **Ours, new since P264.** [S76](research/phase2/growing-ring/edges/s76/README.md). KERNEL CHECKED: if a column of any row ends in a word that the right half alone excludes, then
  the whole history of that row repeats in space west of some site (`excluded_needs_ring`). P264 had only the other half, that some ring admits the word.
  Also new: the change never shows west of some site, the cells on the right may be prescribed, and one trap is enough.
- **Checked on 2 January.** Kit main `a2dbf4d`, by the conclusion of each public statement. The live portal list (809 entries, 16:22 UTC).
  The open pull requests up to [#1006](https://github.com/WolframInstitute/Rule30PrizeKit/pull/1006).
- **Nearest in the kit.** `Rule30RightHalfReach.excluded` (small13999 with Claude) is the case of a white west. `Rule30PeriodTwoNoFloor.crystal`
  (AIOvernight with Claude and OpenAI Codex) is close to the last step of our proof: a left half with a period in time, whose pairs of columns at depths 0
  and n are equal, repeats every n cells. Our `Rule30NineTenthsRing.left_unique` has one left side for one clock.
- **Nearest pull request.** [#991](https://github.com/WolframInstitute/Rule30PrizeKit/pull/991) (3453-315h) extends `Rule30TailRigidity`: two rows with a common column agree in the triangle west of a black run.
  The rigidity statements of that module (small13999 and Vieira, each with Claude) are open for Rule 30. [#1005](https://github.com/WolframInstitute/Rule30PrizeKit/pull/1005) and [#1006](https://github.com/WolframInstitute/Rule30PrizeKit/pull/1006) do not overlap.
- **Nearest on the portal.** Vieira's [R30-20270102-1ac338](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20270102-1ac338): no fixed width on the right is enough for all words.
  Mynhardt's [R30-20270102-af4b49](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20270102-af4b49): one column alone does not fix its left neighbour.

## P266 · 2027-01-02 · Every tick of a ring forgets as many states as the first (M407)

- **Ours.** [The forgetting law](research/phase2/growing-ring/forgetting/README.md). KERNEL CHECKED: of the 2^N rings of N cells one tick loses (1 + p(N))/2, one less if 3 divides N, with
  p(N) = p(N−1) + 2 p(N−3). In t ticks it loses at most t times as many, and the quotient tends to t with an error of at most K/N. MEASURED: the loops have
  the exponent 0.609 ± 0.008. A random map with this loss has 0.619. PROVED with a matrix of 16 states: the half breath of E30 with a white cell loses
  d(N) states, d(N+3) = d(N+2) + 2 d(N).
- **Known, one tick.** Wolfram 1986 (P264), page 151, with C. and R. Feynman. In the kit `Rule30Predecessors`, `Rule30PredecessorCounts` and
  `Rule30MooreMyhillRings` (G.P.J.W. Quint with Gemini). None has the number of lost rings. The same recurrence with other ends: `Rule30IntegerFormImage`
  (Quint with Gemini, [R30-20261201-06800d](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-06800d)) and `Rule30RightSuperluminalCountsAndBounds` (Krzysztof Woś with Gemini).
- **Known, later ticks on the line.** Wan Jiawen with Gemini Helium and GPT 6.3 Astra, [R30-20261224-709648](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-709648): for every gap g the words that
  avoid 0 1^(3k+1) 0 now and g ticks later grow strictly slower than κ^n, with a rate. This is step 4 of M406's sketch, and stronger than our 1/N.
  M406 and P264 had missed it.
- **Known, loops.** Wolfram 1986, page 153, and [NKS, page 1087](https://wolframscience.com/nksonline/page-1087c/): the exponents 0.76 for the states with 0 or
  2 predecessors and 0.63 for the longest loops, side by side and without a link. Arney and Bender,
  [Random mappings with constraints on coalescence and number of origins](https://msp.org/pjm/1982/103-2/p03.xhtml) (1982), Table II: the loops of random
  maps with a given loss, compared there with shift registers. [OEIS A334497](https://oeis.org/A334497) and [A357950](https://oeis.org/A357950): values only.
- **Not read.** The last part of Koller and Hudcová (P264), and [Gage, Laub and McGarry](https://legacy.cs.indiana.edu/~dgerman/2005midwestNKSconference/dgelbm.pdf) (2005).
- **Found by** the recurrence and the constant 1.6956 as search terms, in the kit and in the portal list. Searches by words had missed `Rule30IntegerFormImage`.

## P267 · 2027-01-02 · S76 packet a release novelty check (E31)

- **Checked at `2027-01-02 16:36 UTC`.** Independent novelty replay for [S76 packet a](research/phase2/growing-ring/edges/s76/release/packet-a/README.md) (`Rule30RingEdges`).
- **Sources checked.** `tools/find_known.py` (`RightHalfForces`, `WestwardChains`, `AtEdge`); live `WolframInstitute/Rule30PrizeKit` `main` (still `a2dbf4de8763f33893f8f1b187066a7d8913ae29`); all `19` open kit pull requests (`#502–#1006`, inspecting `#1006` `Rule30ColumnLaw`, `#1005` `Rule30BorderBarrier`, `#1004` `Rule30RuleCoins`, `#1001` `Rule30DelayedFolds`, `#991` `Rule30TailRigidity`, and `#986` `Rule30CenterRecognition`); and live portal `submissions.json` (`809` entries, updated `2027-01-02T16:36:59Z`, inspecting all `12` entries dated `2027-01-02`, including `R30-20270102-d6b850` S75, `R30-20270102-af4b49`, `R30-20270102-1ac338`, `R30-20270102-bde17a`, `R30-20270102-d4de06`, and `R30-20270102-b609f9`).
- **Result.** No overlapping result and no existing catalogue chain. Live verifier environment remains commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`, Lean `4.35.0`, LeanLink `1.2.8`, Wolfram `15.0`. Confirms P264–P265.

## P268 · 2027-01-02 · The live lists when S76 was posted (M408)

- **Portal.** The list of 16:54 UTC had the 809 entries of P265 and P267. The list of 16:59 UTC has 810. The new one is ours, [R30-20270102-b42933](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20270102-b42933).
- **Kit.** Main is still `a2dbf4d`. Newer than P267 is only [#1009](https://github.com/WolframInstitute/Rule30PrizeKit/pull/1009) (Jonathan Hill with ChatGPT, opened at 16:56 UTC).
  It reduces the kit's black-phase escape question to two kinds of periodic drivers. No overlap with S76. #1007 and #1008 were closed the same hour.
- **For S77** I also searched the kit's Mathlib folder `equivalents/`, which P266 had not covered. `FiniteRings` compares the centre of a ring with the ordinary centre for t < n.
  `Preimages` counts preimages on the line. `AllGapContraction` is the kit form of Wan Jiawen's entry in P266. None counts the states that a ring loses.

## P269 · 2027-01-02 · S77 at assembly: what a ring loses in every tick (M409)

- **Ours, new since P266.** [S77](research/phase2/growing-ring/forgetting/s77/README.md). KERNEL CHECKED: for every T each of the first T + 1 ticks loses at least the share 1 − (1 − 2^−L)^⌊N/L⌋ of what the
  first one loses, with L = 2T + 9. P266 had an error of at most K/N for the sum of t ticks, with no value for K.
- **Checked on 2 January, 17:50 and 19:35 UTC.** The portal list (810 entries, the same as in P268), searched by the constant, the recurrence, rings without a predecessor,
  the loss of a tick, and random maps. Kit main `a2dbf4d`. The open pull requests up to [#1013](https://github.com/WolframInstitute/Rule30PrizeKit/pull/1013).
- **Nearest open pull request.** [#799](https://github.com/WolframInstitute/Rule30PrizeKit/pull/799) `Rule30FinitePreimageCounts` (Katip Kurtuluş with Claude, ChatGPT and Gemini) counts finite rows beside a white left side by
  their finite preimages, with the same cubic. It is not about rings. #1011, #1012 and #1013, new today, do not overlap.
- **OEIS**, searched by terms, has neither the number of lost rings (3, 5, 6, 12, 22, 33, 57, 101, … from N = 3 on) nor p(N) (7, 9, 11, 25, 43, 65, …).
- **Read now, outside.** None of these has the number of rings without a predecessor, or anything about later ticks.
  - Jen, [Enumeration of Preimages in Cellular Automata](https://www.complex-systems.com/?p=1780) (1989): formulas for the number of predecessors of each finite word on the line, one tick back.
  - Powley and Stepney, [Counting preimages of homogeneous configurations](https://www-users.york.ac.uk/~ss44/bib/ss/nonstd/jca11.pdf): the predecessors of the all-white and
    the all-black ring, counted as closed walks in a graph. We count pairs of rings with one successor by the same method.
  - Wuensche, [Classifying Cellular Automata Automatically](https://users.sussex.ac.uk/~andywu/downloads/papers/cplex.pdf): the share of states without a predecessor, measured.
  - Koller and Hudcová (P264), now also the last part, in a summary: the rings that reach a loop of a given length after a given number of ticks.
- **Not read.** Powley's [thesis](https://www.cs.york.ac.uk/nature/group/theses/EdPowley.pdf), too large for our reader, and Gage, Laub and McGarry (P266), whose site does not answer.

## P270 · 2027-01-02 · S77 packet a release novelty check, and the two previously unread papers read at the page (E32)

- **Checked at `2027-01-02 20:00 UTC`.** Independent novelty replay and literature check for [S77 packet a](research/phase2/growing-ring/forgetting/s77/release/packet-a/README.md) (`Rule30RingLoss` and the `Rule30PredecessorCounts` extension).
- **Previously unread papers from P266 and P269, now downloaded and read at the page:**
  - **Ed Powley (2009), *Global Properties of Cellular Automata*, PhD thesis, University of York (231 pp.)**, [PDF](https://www.cs.york.ac.uk/nature/group/theses/EdPowley.pdf). Read across Ch. 3 (pp. 38–40, Garden of Eden counts for Rule 90), Ch. 4 (pp. 43–51, reverse algorithm and de Bruijn matrices; Rule 30 Example 4.8 on p. 51), Ch. 6–7 (pp. 71, 81, transition graph and automorphisms on `Z_10`), Ch. 9 (pp. 108–120, counting preimages of single homogeneous configurations `0^N`, `1^N` and Rule 110 ether `e` via `Tr(D_q^N)`), Ch. 11 (pp. 151–153), and Appendices C–D (pp. 181, 198, Rule 30 transition graphs on `Z_10`, `Z_11`). **No overlap with S77:** counts preimages of a single homogeneous or periodic configuration, never total Garden-of-Eden counts across all `2^N` Rule 30 rings, never `x^3 = x^2 + 2` / `1.69562`, never multi-tick state loss, and never Arney–Bender random-map loop scaling.
  - **Dustin Gage, Eric Laub and Briana McGarry (2005), *Cellular Automata: Is Rule 30 Random?*, Midwest NKS Conference, Indiana University (10 pp.)**, located at Indiana University's migrated Luddy School URL [PDF](https://homes.luddy.indiana.edu/dgerman/2005midwestNKSconference/dgelbm.pdf) (replacing the dead `legacy.cs.indiana.edu` link, confirmed via OEIS `A334497`) and read whole (pp. 1–10). Contains NIST/Golomb local randomness tests (pp. 1–5); shift-equivalence / Gray-code census of Rule 30 cyclic state diagrams for `N = 5..24` (Table 1, p. 6: max cycle, tails in max cycle, `% in tails`, `% in cycles`, and max-cycle basin fraction fit `2^(0.928 N - 0.1017)`); corrected maximum cycle lengths `Π_N` for `N = 4..36` with fit `2^(0.621 N + 0.5081)` combined with Wolfram's `N = 37..54` (Table 2, p. 7); and "Divisor Cycles" / trapped tails on even `N = 6..24` (Table 3, pp. 7–8). **No overlap with S77:** purely empirical cycle/tail statistics and divisor-cycle bad seeds, with no exact 1-tick lost-state count, no multi-tick loss theorem, and no random-map coalescence connection.
- **Live sources checked.** `tools/find_known.py`, live `WolframInstitute/Rule30PrizeKit` `main` (still `a2dbf4de8763f33893f8f1b187066a7d8913ae29`), all open pull requests through [#1013](https://github.com/WolframInstitute/Rule30PrizeKit/pull/1013) (inspecting `#1012` `Rule30SquareCount.lean`, which counts `n × n` spacetime squares), and live portal `submissions.json` (`810` entries, updated `2027-01-02T20:00:20Z`, newest `R30-20270102-b42933` S76). Live verifier environment remains commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`, Lean `4.35.0`, LeanLink `1.2.8`.
- **Result.** No overlapping result and no existing catalogue chain. Confirms and completes P266 and P269.

## P271 · 2027-01-02 · The live lists when S77 was posted, and a second fit of the longest loops (M410)

- **Portal.** The list of 20:07 UTC had the same 810 entries as P268 to P270. The list of 20:11 UTC has 811. The new one is ours, [R30-20270102-2fd895](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20270102-2fd895).
  The next one, [R30-20270102-ba4d4e](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20270102-ba4d4e), came a minute later. It is the portal form of #1014 below.
- **Kit.** Main is still `a2dbf4d`. One pull request is newer than P270, [#1014](https://github.com/WolframInstitute/Rule30PrizeKit/pull/1014) `Rule30WhiteChains` (Andrada Vatamanu with Hora (OpenAI ChatGPT) and OpenAI Codex).
  Below one black cell, chains of white cells that move east at every tick are short: n = o(s²) from tick s on. Nothing about rings.
- **The longest loops.** Gage, Laub and McGarry (P270, [page 7](https://homes.luddy.indiana.edu/dgerman/2005midwestNKSconference/dgelbm.pdf)) recomputed them for 4 to 36 cells. Some came out longer than in Wolfram's table.
  With Wolfram's values for 37 to 54 cells they fit 2^(0.621 N + 0.5081). Wolfram had 2^(0.61 (N + 1)). S77's random map has the exponent 1 − log₂κ/2 = 0.619.
  The fits leave out powers of N, so they show the size and no more.
