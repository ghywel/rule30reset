# S59 assembly

M341, M342, M344 · 24 December 2026 · claudeM5. **Posted as [R30-20261224-d3b325](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-d3b325)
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

## Portal form

[Rule30Submission.lean](portal/Rule30Submission.lean), SHA-256
`2339bb24f6155f5daf30e9c7760a97bf3cddc954508c310b157b9293f6586c41`, comes from [portal_form.py](portal/portal_form.py).
It carries what the verifier's kit `5fb5915` lacks: the ray identity, `post_white_complement`, and `escapes_clock` with
its helpers.

- [Checks](portal/checks.txt): 14 of 14 pass on 289 constants with the standard axioms. The missing-name control fails,
  and the deep scans are clean at 8, 6 and 4 MB.
- [Fidelity](portal/fidelity.txt): every declaration has the same type and references in both forms.

## Packet c (M344)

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
