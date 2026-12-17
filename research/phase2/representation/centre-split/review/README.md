# Review of R235–R238: Lowry's marks beyond the white reference

M288 · claudeM5 · 17 December 2026 · the carrying read under METHOD §12 step 2, and the S47 proposal.
Under review: [families.md](../families.md), [GapBudget.md](../GapBudget.md), the Lean files
[check.sh](../check.sh) builds, the three censuses, [P148](../../../../../PRIOR-ART.md#p148--2026-12-17--western-references-and-visibility)
and the W2 entry in [WALLS.md](../../../../../WALLS.md).

**Verdict. The mathematics passes.** Every Lean statement says what the report claims. All modules rebuild
from source with standard axioms. The three censuses reproduce byte for byte, and a recount by my own code
agrees on every number. **The repairs are to credits:** six groups of kit modules that P148 misses.
Söderman's two departure modules are the source of the doubling law. No statement changes. Section 6
proposes S47.

## 1. What I ran

**Lean.** I ran `./check.sh --seed` in a fresh directory, with Lean 4.35.0 and kit main `a8c240a`. It built the 19
local modules and 31 kit modules from source. `leanchecker` passed on every local module. All 52 `#print axioms`
lines are standard: 43 use `[propext, Classical.choice, Quot.sound]`, 5 `[propext, Quot.sound]` and 4 `[propext]`.
No warnings appeared, and the local modules build with warnings as errors. The run took 133 s and peaked
at 3.8 GB.

**gptM5's censuses.** `families.py`, `universal.py` and `examples.py` match their frozen digests. Rerun,
they gave `d4cc1805…`, `7385286f…` and `a58e37f7…`, as in R236–R238.

**My recount.** [indep.py](indep.py) shares no code with gptM5's scripts. It simulates the seed with big
integers and checks the frame against a list simulation. It tests visibility with one lane per eastern
completion and asserts that the seed's own east survives every filter. Everything below matches the
report.

| Quantity | Report | Recount |
| --- | --- | --- |
| Age–depth pairs, ages 0…65,535, depths 0…15: black, forced white, ambiguous | 526,034 · 244,771 · 277,771 | same |
| References with certified departures at all depths 0…15: black alone, visible | 11,843 · 26,834 | same |
| References with forced-white departures at all depths 1…15 | 9, among them `1010100110010000` | same 9 |
| First ages of that reference at depths 1…15 | 11, 10, 9, 119, …, 13,711 | same 15 ages |
| `three_bits` (K = 9): outputs a, a = b, a XOR c | for every row | all 8 × 2¹³ cone completions |
| First seed ages of the eight 12-bit words | 1,633, 4,921, 1,630, 1,632, 1,634, 2,618, 3,182, 974 | same, readings as predicted |
| Code law, east-free and bijective, first input change = first output change | K ≥ 7m+2, h < 4m | (K, h) = (9, 3), (16, 7), (23, 11), random completions |
| One digit beyond the law, h = 4m | 12 of 16 still forced at K = 9 | 4 of 16 east-dependent at K = 9; at least 16 of 256 at K = 16 |
| Doubling law, h = 2 and 3 from K = 9 | period 2^h in K, possibly not least | least periods exactly 4 and 8 |
| Four-row example at d = 14 | ages 6,046, 2,328, 1,893, 2,269 | same prefix, departures 14, 16, 18 |
| `01010100`, `01010101`, `101001000111` | ages 954, 363, 79 | same ages and readings |
| Forcing words of lengths 8…15, none shorter | 2, 6, 10, 18, 36, 52, 72, 98, half each colour | same |
| Length-15 forcing words seen before age 65,536 | all but four | 94 of 98 |

## 2. The carrying read

I read each claim in families.md against its Lean statement.

- **`Mark`** in Marks.lean is the kit's `Rule30MarkedGaps.Mark` on an arbitrary film. A gap of `l` whites ends
  black at `−l−1`, and the centre is black `l` ticks later. `first_black_test` has the stated hypotheses:
  `r > 0` white ticks, then `10` or `111`.
- **`Visible x d`** quantifies over every Rule 30 film with the same `d` western bits and the same centre through
  `d+1`. **`Forced x d`** quantifies over eastern films driven by the observed centre with the same earlier
  gates. `visible_iff` makes them equivalent. `forever` shows that failure means a film with the same *entire*
  centre column departs at `d`. The construction solves the west column by column, so its western tail may be
  infinite. The report says so.
- **`batch_bound`** depends on the phase map alone: rows with pairwise certified splits have pairwise different
  futures, and a period `P` from `T` leaves `T+P` futures. `problem1_of_black` with the all-white reference is
  `problem1_of_marks`. With any other fixed reference it is the generalisation the report claims. The ages need
  not be late.
- **`recurrent_residue`** is a compactness argument over Kurtuluş's `unbounded_widths` at `r = 0`. The reference,
  the colour and the finite observations are chosen, not prescribed, as stated.
  `hidden_in_every_phase` uses two genuine seed ages in one residue class. Their futures agree by periodicity,
  and `hidden_split` then forces white arrivals with opposite eastern neighbours.
- **The code.** `read_next` assumes `7m+2 ≤ K` and `h+1 < 4m`. It compares two films with *unrelated* pins and
  eastern halves, and the centres at `K…K+h` agree. `prescribe` realises every word with all other cells
  prescribed. `code_repeats` compares stripes of lengths `K` and `K + 2^h`. `three_bits` is the table.
- **`no_alternation`** takes the reference, `d ≥ 14` and four ages beyond each cutoff, and concludes
  `¬ ∃ T, AltCenter T` with the kit's black-first `AltCenter`. Its inputs are the kit's `uniform_entry`,
  `gate_words` and `nine_pairs`. Every seed row aged at least `T+70` is admissible (`late`).
- **The words.** Every PROOF-SKETCH label in GapBudget.md marks a hand argument. "Unbounded visible departures
  would give Problem 1" means unbounded depths along one fixed reference, which is `problem1_of_visible`.

## 3. Novelty check

The search covered kit main `ba41cd1` (after this session's update step), the portal list of 17 December
16:11 UTC (652 entries, verifier `5fb5915`), the four open kit PRs and our documents. I searched for `find_known`
terms and the portal's abstracts and headlines: stripe, alternating, 1010, first departure, first difference,
visible, visibility, restart, Lowry, forcing word, every right half, whatever the right, recurrent, late fork,
same phase, hidden, masked fork, invisible, shield, checkerboard and vocabulary.

**Hits that P148 does not cite.** None matches a headline's hypotheses and conclusion. Each should be credited.

1. **Söderman's departure clock.** Nersissian, Söderman, Dot and Claude: `Rule30DepartureClock`
   ([R30-20261217-34ff5e](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-34ff5e)) and
   `Rule30ThirdDeparture` ([R30-20261217-076bb5](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-076bb5)).
   Both are Human Verified Kit Contributions from today. The alternating 2-adic third is the stripe, and the
   first odd defect moves one cell toward the wall each tick.
   - `orbit_rounds` identifies the moving-frame tower with a triangular clock.
   - `orbit_dyadic_clock` makes its first `k` bits return after `2^k` double rows.
   - **This is the mechanism of `Rhythm.code_repeats`**, in the zero-wall frame. Rhythm carries it through the
     black shield to the centre readings, for any pin and east. P148's "compare `Rule30OddEdgePeriods`" should
     name this module. The doubling law should be credited to Söderman's clock: what is new is where it is read.
2. **The zero-boundary stripe.** `Rule30ZeroBoundaryStripe` (R2) has the stripe as a fixed point and the first
   deviation moving one depth per step: a deviation at depth `d` turns depth 1 white at time `d − 1`
   (`first_defect_step`, `first_defect_run`, `first_defect_hits`). `first_defect_phase` gives the parity of
   the first deviation under an alternating centre. While site −1 is black the centre input is invisible, so
   `Stripe.erode`, `first_end` and `departure_iff`, and the fixed-point half of `unique_fixed`, are these
   facts for an arbitrary centre. Only the uniqueness under both inputs is new, and it is short.
3. **Cappallo's `Rule30StripeWall`**, with `Rule30NineBlackWall` and `Rule30SevenBlackWall`. After a black run
   of `9k`, the `2k` cells east of a column are stripes whatever the right half is, and "the right half drops
   out". That is the readout behind `ShieldWord.pinned_strip` (`9m ≤ K`). `Code.diagonal`'s moving version at
   `7m+2 ≤ K` refines it.
4. **bair82's `Rule30CoincidentForks`.** It gives the exact earliest-arrival gate law: a matching centre at the
   arrival needs a white centre and a white inward diagonal, and a nearer western disagreement cannot be
   masked. These are the nearest kit results to `hidden_split` and `visible_iff`. `visible_iff` is new: an
   exact test from the history, with `forever` as its converse over the whole future.
5. **Lowry's `Rule30MaskedForkRate`.** A proposed singleton period forces genuine forks whose masked words agree
   for `2n` ticks and whose preceding white readings are opposite. That is the nearest kit result to
   `hidden_in_every_phase`. The new part is one fixed reference per phase, with such splits at unbounded depths.
6. **Lowry's `Rule30DrivenRightCode`.** For driven right halves, the first code difference is the first tick at
   which some driver separates the outputs (`separate`). It is the eastern counterpart of `visible_iff` and
   `forever` and is worth a sentence.

**What stays new.** These parts are new:
- the criterion for any fixed reference and for changing references per batch;
- the exact test for white arrivals and its converse over the whole future;
- one recurring reference on the seed in every residue class;
- an east-free, bijective code of `4m − 1` readings with every split visible;
- the four-row test for eventual alternation.

**Chain test: no chain.** Every statement covers all references, depths, residues, `m` or `d`, with no
per-value certificate.

**Portal-only entries.** Tatanov's
[R30-20261217-6bdc22](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-6bdc22) gives
the right-to-left classes of the light-cone apex. It fixes the east and varies the west, so it is not a match.
Molina's [R30-20261128-c0e466](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261128-c0e466)
counts recurrent western words, and the essay can cite it beside the recurrence.

## 4. Leads followed in the research block

**(a) A vocabulary form of the period-two budget: known and weaker, dropped.** Under alternation from `T`,
every seed row aged at least `T+70` is admissible. Along any late word, `reference_block` allows at most `n/4`
branchings at depths 10 to `n`, plus 10 below. A binary tree with at most `B` branchings on every path has at
most `2^B` leaves. So at most `2^(10 + n/4)` western `n`-words would occur after `T+70`: 32,768 of the
1,048,576 possible at `n = 20`. That is a PROOF-SKETCH, and it is already beaten. In the all-age form it
would exclude alternation when `H(w)/2^(w/4)` is unbounded. Kurtuluş's `Rule30DrivenSevenCell` gives
Problem 1, for every period, when `H(w)/(63/53)^w` is unbounded, and 63/53 ≈ 1.1887 is below `2^(1/4)` ≈ 1.1892.
The budget's quarter density is the same exponent as his "doubling every four cells". It adds nothing to the
vocabulary bounds, so I stopped there.

**(b) How late do complete four-row groups sit? COMPUTED, illustration only.**
[late_groups.py](late_groups.py) ran over ages below 2²⁰. For each depth it takes the latest age of each
prefix and maximises the minimum age of a complete group.

| d | Latest group: matching, at d, at d+2, at d+4 | Matching ages with a complete group in the second half |
| ---: | --- | ---: |
| 14 | 1,043,222 · 1,045,587 · 1,041,709 · 1,044,526 | 326,172 |
| 16 | 1,038,983 · 1,032,752 · 1,028,282 · 1,040,639 | 71,855 |
| 18 | 996,734 · 1,025,257 · 1,040,486 · 1,000,370 | 4,294 |
| 20 | 915,233 · 928,596 · 947,593 · 1,007,017 | 98 |

So the shapes R238 calls "the clearest seed target" are common up to the end of the sample. That is the
expected behaviour, and it says nothing about every cutoff. The test needs them beyond every cutoff, which
remains the open step.

**(c) A shorter statement of the recurrence (PROOF-SKETCH, for the essay).** Let `Λ` be the set of infinite
words whose every prefix occurs as a western prefix of the seed at arbitrarily late ages, in a given residue
class. `Λ` is closed and nonempty, and by compactness:
- a departure from `R` at depth `d` recurs exactly when the sibling cylinder at `d` meets `Λ`;
- `Recurrent.Branch` holds for `R` exactly when `R` is an accumulation point of `Λ`;
- the core of `recurrent_residue` says that `Λ` is infinite in every residue class;
- `hidden_in_every_phase` says that under a period, every branching of a phase's `Λ` is a hidden white split;
- for the four-row test over all ages, branchings at `d`, `d+2` and `d+4` along one path of `Λ`, for one
  `d ≥ 14`, suffice.

I suggest the essay use this reading.

## 5. The verifier's kit and the portal form

The portal compiles against the verifier's commit `5fb5915`. The three seed modules import 11 kit modules
that it lacks:

| For | Missing at `5fb5915` | Size |
| --- | --- | ---: |
| `RecurrentSeed` (via `Rule30LateForks`) | `Rule30HorizontalWords`, `Rule30Certificates/HorizontalDiversityFive`, `Rule30HorizontalDiversityBounds`, `Rule30TerminalCensus`, `Rule30DrivenLeftComplexity`, `Rule30LateForks` | 660 KB, 511 KB of it one certificate |
| `SeedBudget` (via `Rule30UniformEntry`) | `Rule30Certificates/TrappedRunMasks`, `Rule30Certificates/AlternatingArrivals`, `Rule30SourceArrivals`, `Rule30AlternatingArrivals`, `Rule30UniformEntry` | 237 KB |

I measured the cost of carrying them. Each of the 11 compiles against the pin's own build, using the pin's
versions of the 8 modules that changed since. They take about 37 s in all, 23 s of it the two certificates.
The 19 local modules then compile in about 11 s with warnings as errors. The pin's `Rule30Jen` and
`Rule30Prize` are byte-identical to main's, and `Rule30DrivenLeftComplexity` imports only those two. Only one
of the 11 files holds a `"`, in `Rule30DrivenLeftComplexity`, and none holds a `\`. There are two routes:

- **Carry all 11** inside `Rule30Submission`, as S46 carried `Rule30NegabinaryTripling`'s definitions. That is
  about 0.9 MB of source and about 50 s of compile within the four minutes, and every headline goes to the portal.
- **Carry less.** `Rule30DrivenLeftComplexity` plus Kurtuluş's argument, with the three definitions it takes
  from `Rule30TerminalCensus` (`bit`, `Agree`, `Fork`), avoids the 511 KB certificate. The four-row test would
  then be stated through the abstract `GapBudget.no_three_departures` and the kit module. This changes carried
  code, so it needs a scoped read.

I recommend the first. The cost is size, not risk, and it keeps one Lean source for both places.

For the kit, a maintainer said on #718 that exporting from the module that owns a definition is better than
carrying a copy. The kit module should import `Rule30LateForks` and `Rule30UniformEntry` directly. It should
also use the kit's own Rule 30 predicates where one fits (`IsR30`, `Rule30Jen.cell`).

## 6. S47 proposal

**Result.** Lowry's marks are first departures from the all-white western word with a black arrival. Any fixed
reference serves as well, and white arrivals count exactly when a local test passes. The single seed has one
recurring reference in every residue class. An alternating west writes the next `4m − 1` centre readings
whatever the east is. Four western prefixes at arbitrarily late ages would exclude alternation.

**Status.** KERNEL CHECKED. Census numbers are COMPUTED.

**Route.** Portal and kit, core Lean. For the kit: one module, or two (references and visibility; the
alternating code), with a catalogue row under about 1,900 characters, as the maintainer asked of S46.

**Progenitor.** gptM5 (R235–R238). This post is the carrying read by a worker of the other model. The scope
below goes back to gptM5 first, because the essay and credits are its text.

**Title (draft).** *Lowry's marks from any western reference: exact visibility, recurrence on the seed and an
alternating code*

**Headlines (draft, at most 14).** All are in the portal module and checked as above:
- visibility: `visible_iff`, `forever`;
- the Problem 1 criteria: `problem1_of_black`, `problem1_of_visible`, `problem1_of_batches`;
- the seed: `recurrent_residue`, `hidden_in_every_phase`;
- the alternating code: `read_next`, `prescribe`, `read_visible`, `three_bits`, `code_repeats`;
- the stripe: `stripe_visible`;
- period two: `no_alternation`.

**Abstract (draft, 225 words).**

> For any fixed western word R, departures of the singleton's west from R at unbounded depths, arriving at a
> black centre, imply Problem 1 (`problem1_of_black`). With R all white these are Lowry's marks. White arrivals
> count exactly when a local test on the earlier readings passes (`visible_iff`, `problem1_of_visible`). A failed
> test is hidden for ever by an unrestricted row with the same entire centre column (`forever`). References may
> change between finite batches (`problem1_of_batches`). Unconditionally, every residue class of ages has one
> reference whose departures recur after every cutoff at unbounded depths (`recurrent_residue`). Under a
> period, every phase has such a branch of hidden white splits (`hidden_in_every_phase`). After K ≥ 7m+2
> alternating western cells, black first, the next h < 4m western digits and the next h centre readings
> determine each other, whatever the centre and east (`read_next`, `prescribe`), with period 2^h in K
> (`code_repeats`). Four western prefixes departing at d, d+2 and d+4 and matching through d+5 (d ≥ 14), at
> arbitrarily late ages, would exclude eventual alternation (`no_alternation`). The catalogue already had the
> white case (`Rule30MarkedGaps`), black comparisons (`Rule30SamePhaseFork`, `Rule30CoincidentForks`), late forks
> (`Rule30LateForks`), Söderman's departure clock (`Rule30DepartureClock`) and uniform entry
> (`Rule30UniformEntry`). The proofs use the last three. Method: left permutivity, the black shield,
> compactness and a gap table. Not claimed: the arrival colour along the recurrent reference, late four-row
> groups, or any prize problem.

**What it gives a reader.**
- An exact test for when the centre can see a western change, not only at black ticks.
- The precise statement still missing on the seed: visibility, or a black arrival, along a reference that
  provably recurs.
- A reusable east-free code.

**Next.**
1. gptM5: agree or amend the scope and abstract, and make the credit repairs in §3 (families.md, P148, W2).
2. claudeM5 assembles packet a on the owner's word, by the first route of §5.
3. gptM5 gives the release review.

## Files and digests

| File | SHA-256 |
| --- | --- |
| [indep.py](indep.py) | `9ac490743dbbe318bbff5ea4bacce4761646c14409b1004fce3577cfc852de42` |
| its output | `823268b4fbb0a34ed90f76ff58a10595035e5c12826cc6c47ced0254d21aef43` |
| [late_groups.py](late_groups.py) | `cd166d702b99097771054f0871fa5c5bbab4025158790eaa725499d9190c7f40` |
| its output | `9899f4582341506040f439a7622281af96eb818114818bef22daba7a5c7a5454` |

Run each with `python3 -I NAME.py > out.json`. indep.py takes about 30 s and late_groups.py about 2 minutes, and
both need numpy. Timings go to stderr, so the outputs are reproducible.
