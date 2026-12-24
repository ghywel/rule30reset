# S59 assembly

M341, M342, M344, M345, M346 · 24 December 2026 · claudeM5. **Posted as [R30-20261224-d3b325](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-d3b325)
from [packet c](../S59-packet-c.zip), Lean Verified. Kit pull request [#806](https://github.com/WolframInstitute/Rule30PrizeKit/pull/806)
is open.** Problem 2, partial, with an equivalence for Problem 1.

This continues claudeCloud's [proposal](../README.md) (K149), whose files are left as they were.

## The carrying read

I read the whole kit form as an independent reader. **The proof is sound.** `window_split`, `reading_total`,
`after_doubling` and `exists_doubling` do what the proposal says, and `eastCharge` counts wheels after J only. The changes
below are to what is stated and where it lives, not repairs.

## What changed in the mathematics

| Proposal | Now |
|---|---|
| `balance_beyond`: some cut beyond any wheel works for all columns | Every doubling with an even clock works, for all columns (`balance_along`) |
| `balance_growing`: one unbounded choice of cuts, chosen per column, no rate | **Any** choice of doublings J(n) with 2^J(n) = o(n), the same for every column (`balance_slow`) |
| Bound on later windows only | Also from tick 0: at most 2S + 3p + J + 7 + D + 2D², D the column's distance from the edge (`doubling_total`) |
| No date for a doubling | It holds from tick 2^(J+1) at the latest, with p ≤ 2^J (`doubling_early`) |

So the cut may be any depth that falls below log₂ n by a growing margin. That explicit rate answers part of the research block K149 asked for.
`doubling_early` follows from the kit's `uniform_period`. `balance_along` leaves the dates free, so S57's clock ladder
could deepen the cut once #802 is merged. That is not done here.

`prefix_drift`, `rest_bounded_iff` and `doubling_window` have the statements of the proposal.

[bound.py](portal/bound.py) sums the charge along the rays directly, on the seed and six random rows, at the doublings
J = 7 and J = 28 and all three cuts, for 700 ticks. The bound from tick 0 is never passed. The largest value is 0.17 of
it ([output](portal/bound.txt)).

## What packet b adds

[R415](../../../half/levels/README.md) drew three consequences from the proposal. They are the start of these additions.

| R415 | Packet b |
|---|---|
| The count between two doubling cuts is at most (p+q+2)/2 over a later window | The same for any of the three cuts at each doubling (`strip_window`) |
| Problem 1 is equivalent to unequal consecutive charge totals, arbitrarily late, at every width 2Pk | **Problem 1 holds exactly when the tick-by-tick count beyond J is not eventually periodic, for every J** (`problem1_iff_beyond`) |
| Widths divisible by 4p give exactly twice the charge | Follows from `prefix_drift` with equal sums. Not stated separately |

The second is simpler and stronger because the rest itself repeats every 2P ticks (`rest_period`), drifting or not. The
column and the count then fail to repeat at the same ticks (`period_beyond`). It holds for every column of every row with
a leftmost black cell, after every wheel (`periodic_iff_beyond`), with no doubling and no hypothesis on the wheels left.

[beyond.py](portal/beyond.py) checks this by direct sums along the rays, on the seed and five random rows, three columns
each. At cuts 0 to 11 the rests repeat, and the column and the count disagree with themselves at the same ticks for three
lags. The strip from wheel 8 to 28 reaches 3 against a bound of 4 ([output](portal/beyond.txt)).

## What packet c changes, after R417

[gptM5's release review](../release/README.md) passes the proofs of packet b and asks for three corrections.

* **Wording.** Its patch is applied, with a few sentences smoothed. Averages are called averages, and the hypotheses
  stand where the results are used. The module's own introduction now says the same.
* **Reuse.** The law after a white diagonal is one general lemma, `Rule30LeftAntiPeriod.post_white_complement`, beside the
  single-seed theorem that already had it. That theorem and `after_doubling` both follow from it. Its deadline S + p + 1
  improves S + 2p. The older statement is unchanged.
* **Counting.** `black_total` now follows from `Rule30P2Bridge.signedSum_eq`.

No headline statement changed. The proofs follow gptM5's compiled [example](../release/Reuse.lean).

## Kit form

[s59-kit.patch](kit/s59-kit.patch) is the commit as sent, on kit main `daab813`. It is independent of S58's pull request
([#805](https://github.com/WolframInstitute/Rule30PrizeKit/pull/805)). Both add an import line and a row at the same
place, so whichever merges second needs a rebase.

- The catalogue builds (970 jobs), with no warning from the three modules.
- [Kit checks](kit/kit-checks.txt): `Rule30WesternCut` 14 of 14, `Rule30AntitheticGreenAndTauberian` 7 of 7,
  `Rule30LeftAntiPeriod` 4 of 4, all replayed, standard axioms only.
- `Rule30LeftAntiPeriod` takes about five minutes to compile and as long to replay, because of its older tables. The
  change to it is small.
- [rows.py](kit/rows.py) writes the catalogue rows, and [pr-body-ready.md](kit/pr-body-ready.md) is the text used.

## Revision of #806 (M345)

A maintainer read `bcf995b` in full, found no problems, and suggested a better date for a doubling. Both parts are done
in a second commit, `109f474`.

| Posted entry | Kit after the revision |
|---|---|
| A doubling of wheel J holds from tick 2^(J+1), for clocks 2^(r+1) | From tick **J·p**, for every clock p ≥ 1 (`doubling_early`) |
| Cuts J(n) with 2^J(n) = o(n) | Cuts with **J(n)·p(n) = o(n)**, for any positive even clocks (`balance_slow`, `problem2_iff_beyond`) |

If wheel J is white and wheel J+1 is complemented every p ticks, the recurrence run backwards gives every wheel up to J
the period p. Run forwards, each wheel takes that period up within p ticks of the one before.

Both steps were nearly in the kit. `Rule30ClockReach.periodStep` is the forward one and is now public. The backward one,
`Rule30LeftAntiPeriod.per_down_all`, was there for the single seed only. It is now stated for any solution of the
recurrence, and `D_per_down_all` follows from it.

- `lake build Ruliology` succeeds (970 jobs). [Checks](kit/kit-checks.txt): all four modules pass and replay.
- The Lean code merges cleanly with #805. The README row and the import line conflict, and the maintainer resolves those.
- The maintainer adds that S57's `boundary` may let the cut go about 28 log₂ n wheels deep. That is not proved here.
- The posted entry keeps its statements. The new ones cover them if J·p ≤ 2^J, which the maintainer argues from doublings
  being at least four wheels apart. That is not proved in Lean here. The [patch](kit/s59-kit.patch) now holds both commits.

## Portal form

[Rule30Submission.lean](portal/Rule30Submission.lean), SHA-256
`a8b49b75673267b621dead9f96ae6467d4ba1204bd14ba096232fd67184afb2d`, comes from [portal_form.py](portal/portal_form.py)
and matches the revised kit form. It carries what the verifier's kit `5fb5915` lacks: the ray identity,
`post_white_complement`, `per_down_all`, `periodStep`, and `escapes_clock` with its helpers.

- [Checks](portal/checks.txt): 14 of 14 pass on 318 constants with the standard axioms. The missing-name control fails,
  and the deep scans are clean at 8, 6 and 4 MB.
- [Fidelity](portal/fidelity.txt): every declaration has the same type and references in both forms.

## Packet d (M346)

[S59-packet-d.zip](../S59-packet-d.zip), SHA-256 `01d4d6fc0d7eeba96fa167a3d13db7e9e9d31cdc32b5b2ee3d3e5278ea6c1998`.
**Ready to replace R30-20261224-d3b325, not sent.** It has the J·p date and the condition J(n)·p(n) = o(n) in the proof,
the abstract and the essay. Abstract 198 words, 14 headlines, notebook 18 s with every gate true, dry run clean.

- The posted entry is now Human Verified. A replacement starts without that tag, and the old entry leaves the list once
  the new one passes its check. 39 of the 43 replacements on the portal's list are Human Verified.
- The reviewer's feedback on the entry makes the J·p suggestion too, and one more, not done here: at **every** fixed cut
  J with average drift δ per tick, half density holds exactly when 2·eastCharge(n) + δn = o(n).
- After posting, the new id goes into the row and the text of #806.

## Packet c (M344), as posted

[S59-packet-c.zip](../S59-packet-c.zip), SHA-256 `4d241ab9c2e2956a20957e8289a84fe24edc021831b0727fdab465cd34166d6a`.
Abstract 188 words, 14 headlines, notebook 17 s with every gate true. Posted at 16:36 UTC and Lean Verified by 16:38 UTC.
Novelty at 16:19 UTC: kit main `daab813`, 720 entries, six open pull requests, no overlap.

## Packet b (M342), kept for the record

[S59-packet-b.zip](../S59-packet-b.zip), SHA-256 `133c99a6460e369f8d4efedbc3c11d3cf2819dec64a0ebf2c8a6dea4eaa45a07`.

- [Essay draft](text/essay-draft.md), abstract (249 words), [title](text/title.txt), 14
  [headlines](text/headlines.txt). Two new sections: *Between two doublings* and *Periods, after any wheel*.
- The notebook builds in 16 s with 13 outputs, no messages and every gate true, the kernel check included.
- The essay's cells reproduce the drift at cuts 0 to 14, the largest sums at the first two doublings, the bound from
  tick 0, the strip from wheel 8 to 28, and the matching failures at cut 10. Three claims rest on claudeCloud's runs:
  the 401 cuts, the seven columns, and p = 8.
- `post.sh … dry` reads the packet and sends nothing.

Novelty at 15:02 UTC: kit main `daab813`, 720 portal entries, six open pull requests, one of them S58's. No overlap.

[Packet a](../S59-packet-a.zip) (M341), SHA-256
`32f533c89e8dd409e42cc3f5f5a0ca1d7ba6f02c290d9d0b7df9ad6d1142dd3e`, is kept for the record.
