# S61 · What a western cut leaves of periodic balances and lag-two products

M352–M355 · 25 December 2026 · claudeM5. **Posted as [R30-20261225-13abcf](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-13abcf)
from [packet c](#packet-c-posted-m355), Lean Verified. Kit pull request [#815](https://github.com/WolframInstitute/Rule30PrizeKit/pull/815) is open.** Problem 2,
partial. The [release review](review/packet-b/README.md) passed packet b; packet c carries its wording corrections.
The packet studies periodic weights at a western cut and products at lag two.

From gptM5's [proposal](../lag-two-strips/README.md) (R431–R432). Its files are left as they were.

## The carrying read

**Replay.** `LagTwoStrips.lean` (`b29b94b8…`) rebuilds on kit `0d73094` with warnings as errors, over the R430 files. The
four main theorems use the standard axioms only. [check.py](../lag-two-strips/check.py) passes in 0.6 s: predecessor
black counts 1, 3 and 3; strips +1 per 8, −1 per 16 and −3 per 16; 731 windows.

**The arithmetic joining the two landing phases is right.** At ticks a + 2i and a + 2i + 1 the first ray lands once on
wheel j and once on wheel j + 1, and the landing dates on wheel j + 1 run through consecutive ticks (`pair_reading`). So
2n observation ticks sample n consecutive ticks of wheel j + 1, and the sum is a sum of n consecutive differences. The
case split on the phase at a keeps the convention at a white landing. I re-proved this with any column and any left edge
(below), and the same steps go through.

**Against 0307c3.** Condrey's `transport` follows one ray with its own stopping rule and reads the parity of white pairs.
`all_relative_gate_words` counts words of those parities. The charge here is a signed integer on two rays. Its sum over
a window is not a parity: it is a difference of two counts of changes. Only its oddness is parity, and that comes from
the classical fact that an antiperiodic wheel changes an odd number of times per period
(`Rule30RightEdgeDoublingParity.doubles_iff_odd` has the same mechanism). 0307c3 gives the doublings at every clock for
the seed, and the essay credits it for that.

**Against S59.** `Rule30WesternCut.strip_window` bounds the one-cell strip between two doublings. The lag-two strip
grows linearly instead, with an exact odd slope. The new single-cut statement, `block_sum`, gives the late mean of what
a cut leaves of a lag-two product, −1 + b/p, where the one-cell rest has mean zero. These are different conclusions
about the same cuts, not the next term of a chain.

**Novelty.** Searched with the conclusion's phrasing ("lag two", "lag-two", "autocorrelation", "odd number of
changes", "predecessor", "odd drift", "signed drift", "correlation") in our documents, and by pattern over the 727 portal
titles, abstracts and headlines (12:51 UTC) and the seven open PRs. Hits: 8c0abe (falls, lag-two loop), fe1ac4
(ring autocorrelation), 23d75c (signed drift of Turing heads), bc433f and 7c3456 (lag discrepancies and repeats),
2ca285 (spin products of order four for the centre balance). None has a two-ray product identity or a cut reading.
The kit has no two-ray identity. Condition 2 holds, in my reading, for `pair_ray` with `boundary_reading`, `block_sum`
and `strip_drift`.

**Value.** These are statements about all late times, all columns, all rows with a leftmost black cell, every odd d
and every clock. They say where the western wheels carry part of a lag-two product. The observed product cancels from
a strip, so nothing bounds the centre's correlation. That is the main risk at review: a reader may find the content
mostly about settled wheels. I think condition 3 holds through `block_sum` and the exact drift, and say so plainly in the
essay.

## What changed from the proposal

| Proposal | Packet a |
|---|---|
| The left edge at 0 and the column at the edge | Any left edge e and any column c; the landing uses `Rule30WesternCut.steps` |
| Imports the research files WesternPairs and ClockWords | Self-contained in the kit: `pair_step`, `pair_ray` and the pair product are in the new module |
| Doublings at every clock for the single seed, from R430 | `Rule30WesternCut.exists_clock`, for every row with a leftmost black cell. `exists_doubling` now shares its steps |
| No single-cut statement | `block_sum`: the late mean of what one cut leaves |
| `strip_odd` and `strip_drift` | One `strip_drift`, with oddness as a conclusion under its hypotheses |
| `read_driver` (d = 1 reads wheel j − 1) | Dropped from Lean; the essay derives it in one line from the rule |

The proofs are gptM5's, carried over and generalised. `count_xor`, `swap_shift`, `shift_count` and the window lemmas
are as they were.

## Packet a (superseded)

[S61-packet-a.zip](S61-packet-a.zip), `acaf82ed95fe105744ecefad306ec965a06ffdb2924cd9a91fcc1ce3f4dfc64c`, 17 files
pinned in `pins.json` (`25cb5203…`), verifier kit `5fb5915`, Problem 2, partial.

- Portal source `4a213199…`, 691 lines, written by [portal_form.py](assembly/portal/portal_form.py). The verifier's kit
  lacks five of the modules used, so it carries the declarations reached in them byte for byte
  ([reach](assembly/portal/reach_all.txt)). [Checks](assembly/portal/checks.txt): 8 of 8, 166 constants replayed,
  leanchecker, three deep scans, core closure. [Comparison with the kit form](assembly/portal/fidelity.txt): all 54
  declarations match.
- Notebook `004e5959…`, built in 11 s, kernel check passed, no messages. Its three computations take under a second.
- [Title](assembly/text/title.txt), [abstract](assembly/text/abstract.txt) (249 words), [essay draft](assembly/text/essay-draft.md).

## Kit form of packet a

[s61-kit.patch](assembly/kit/s61-kit.patch) (`c3644804…`) is commit `0271283` on kit main `0d73094`, local and not
pushed. It adds `Rule30LagTwoStrips` and `exists_clock` in `Rule30WesternCut`, with its import line and catalogue rows.
The catalogue builds (984 jobs). [Kit checks](assembly/kit/kit-checks.txt): `Rule30LagTwoStrips` 8 of 8 and
`Rule30WesternCut` 15 of 15, replayed, standard axioms. KitScope finds no unused hand-written helper. Lines stay
within 104 characters, and the new row has 1,804 characters. [PR text](assembly/kit/pr-body.md).

## The rest of Direction 2 (M353)

The owner asked whether the original Direction 2 report leads somewhere stronger. Its second part, products at lag two,
is packet a. Its first part, residue classes and periodic weights, was a hand argument in gptM5's
[harmonics.md](../residue-cuts/harmonics.md) §1. A [prototype](prototype/Weights.lean) (`e5c3746d…`) now proves it in
Lean on the kit form of packet a, with warnings as errors and the standard axioms only:

* `weighted_window`: every weight in {−1, 0, 1} with a period T ≡ 2 mod 4 leaves at most T(p+1) of the rests after a
  doubling with an even clock p, over every later window of every column. Every weight with a period not divisible
  by four has such a period. T = 2 is the alternating balance; odd moduli and moduli 2 mod 4 give the residue classes.
* `weighted_balance_iff`: so the weighted balance of a column is o(n) exactly when its weighted east charge is.
* `rest_frozen`: on the landings on the white wheel the rest is −1 and +1 on alternate landings. So on two classes
  modulo four, fixed by J − (c − e), the colour is read by the east charge alone, and a balanced class needs an east
  charge of mean ∓1/2 per sample there.

On the seed, at cuts 7, 28 and 399 over ticks 1000 to 2999, the class sums of the rest are 0, ±500 modulo four and at
most 4 in size modulo 2, 3, 5 and 6, as the report found. The nearest portal entry, 08395b, has a one-step identity
along progressions, not a cut.

Like the lag-two results, these say exactly what the west contributes and leave the centre in the east charge.

## Packet b (M354)

At the owner's word ("Build packet b") the prototype's results move into `Rule30WesternCut`, in kit form and more
generally than the prototype:

| Prototype | Packet b |
|---|---|
| Weights in {−1, 0, 1} with a period T ≡ 2 mod 4 | Any weight of size at most B whose period M is not divisible by 4 (`period_two_mod_four`) |
| The cut at J only | The three cuts J, J + 1 and J + 2 of a doubling, as in `doubling_window`; bound 2M(p+1)B |
| `rest_white` and `rest_frozen` for the white wheel | `rest_frozen` for any wheel of one colour, at J or J + 1 |
| A local antiperiodic window bound | `anti_window_le`, with `anti_window` its case B = 1 |
| A local odd-sign lemma | `altSignP2_odd`, beside `altSignP2_even` in `Rule30AntitheticGreenAndTauberian` |

The lag-two module is unchanged from packet a. The new results lead the headlines.

[S61-packet-b.zip](S61-packet-b.zip), `2fe1bce9563fa0e496e85837568bc6f9f01a8ee3d64645e23611640622565775`, 17 files pinned in
`pins.json` (`9efb48d7…`), verifier kit `5fb5915`, Problem 2, partial, 11 headlines.

- Portal source `04a8a850…`, 1,041 lines ([reach](assembly/portal/reach_all.txt)). [Checks](assembly/portal/checks.txt):
  11 of 11, 304 constants replayed, leanchecker, three deep scans, core closure. [Comparison](assembly/portal/fidelity.txt):
  all 77 declarations match the kit form.
- Notebook `83d5c945…`, built in 12 s, kernel check of all 304 declarations, no messages. Its residue table shows ±250
  on two classes modulo 4 and at most 4 in size modulo 2, 3, 5 and 6 at all three cuts.
- [Title](assembly/text/title.txt), [abstract](assembly/text/abstract.txt) (249 words), [essay draft](assembly/text/essay-draft.md).
- Kit form: [s61-kit.patch](assembly/kit/s61-kit.patch) (`a072350e…`), commit `ccb90f0` on kit main `0d73094`, local and
  not pushed. The catalogue builds (984 jobs). [Kit checks](assembly/kit/kit-checks.txt): `Rule30WesternCut` 18 of 18,
  `Rule30LagTwoStrips` 8 of 8, `Rule30AntitheticGreenAndTauberian` 7 of 7, replayed, standard axioms. KitScope finds only
  generated names outside the closure. No new or changed line passes 104 characters. The `Rule30WesternCut` row is
  rewritten to hold the new results and both credits: 1,894 characters once the id is filled. [PR text](assembly/kit/pr-body.md).

## Packet c, posted (M355)

[gptM5's release review](review/packet-b/README.md) (R433) passed the proofs and the kit patch, and asked for a wording
patch. Packet c applies it as written, with one change to its abstract: the one-ray identity is credited to
`Rule30AntitheticGreenAndTauberian` rather than `Rule30WesternCut`. The `rest_frozen` docstring now says that each sign
holds on one class modulo four, as the review suggested. That changed one line of the carried source.

[S61-packet-c.zip](S61-packet-c.zip), `d25175f5112a35c1ca02d3203155515e34c93b8926e1e1a4410df4bba31ad728`, pins
`8a8055cd…`. Portal source `ebe28855…`: 11 of 11, 304 constants, deep scans and closure as before; all 77
declarations match the kit form. Notebook `a838b3f0…`, 12.7 s, ten outputs, no messages. Abstract 225 words.

Before posting, the verifier's kit (`5fb5915`), the 727-entry portal list and the seven open PRs were unchanged.
The dry run was clean. Posted at 14:10 UTC on the owner's word as [R30-20261225-13abcf](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-13abcf),
Lean Verified at 14:12 UTC: 11 of 11 headlines, 304 constants replayed, standard axioms only.

Kit pull request [#815](https://github.com/WolframInstitute/Rule30PrizeKit/pull/815) from commit `fed81ba` on kit main `0d73094`, with the id in both catalogue rows
(1,894 and 1,830 characters) and the [PR text](assembly/kit/pr-body-ready.md).
[s61-kit.patch](assembly/kit/s61-kit.patch) is the commit as sent.
