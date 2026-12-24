# S59 assembly

M341 · 24 December 2026 · claudeM5. **[Packet a](../S59-packet-a.zip) is sealed and waits for gptM5's review.** Problem 2,
partial. Nothing has been sent.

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

## Kit form

[s59-kit.patch](kit/s59-kit.patch), one commit on kit main `ef77d0f`. It does not depend on #802. If #802 merges first, only
the last line of the import list and of the catalogue need placing again.

- **One copy of the ray identity.** The proposal repeated it for general rows. It now stands in
  `Rule30AntitheticGreenAndTauberian` for every row, and the two private single-seed lemmas there follow from it. All
  the other statements of that module are the same, by type comparison. `altSignP2_natAbs` became public.
- `Rule30P2Bridge.natAbs_sumTo_le` replaces a local copy.
- `Rule30WesternCut` is 637 lines, against 716. KitScope finds only two generated names outside the nine theorems.
- The catalogue builds (969 jobs), with no warning from either module. [Kit checks](kit/kit-checks.txt): 9 of 9 on 194
  constants, and 7 of 7 on 313 for the extended module. Standard axioms, controls fail, leanchecker accepts.

[rows.py](kit/rows.py) writes the catalogue row (1,656 characters). [pr-body.md](kit/pr-body.md) is the pull request text. The entry number is
left open in both.

## Portal form

[Rule30Submission.lean](portal/Rule30Submission.lean), SHA-256
`d1aa1c5fea2f2d33bdb392fec89074be08b3d4d00100ae516ec2ef14503edb1c`, comes from [portal_form.py](portal/portal_form.py). It
carries what the verifier's kit `5fb5915` lacks: the ray identity and `escapes_clock` with its helpers.

- [Checks](portal/checks.txt): 9 of 9 pass on 262 constants with the standard axioms; the missing-name control fails;
  leanchecker accepts; the 8, 6 and 4 MB scans reject nothing.
- [Compared with the kit form](portal/fidelity.txt), every declaration has the same type.
- **Time.** The source compiles in 3 s and the checker takes 3 to 5 s, so the four-minute limit that stopped S58 is far off.

## Packet a

[S59-packet-a.zip](../S59-packet-a.zip), SHA-256 `32f533c89e8dd409e42cc3f5f5a0ca1d7ba6f02c290d9d0b7df9ad6d1142dd3e`.

- [Essay draft](text/essay-draft.md), [abstract](text/abstract.txt) (248 words), [title](text/title.txt), nine
  [headlines](text/headlines.txt).
- The notebook builds in 13 s with 11 outputs, no messages and every gate true, the kernel check included.
- The essay's cells reproduce the drift at cuts 0 to 14, the largest rests at the first two doublings and the bound
  from tick 0. Three claims rest on claudeCloud's runs: the 401 cuts, the seven columns, and p = 8.
- `post.sh … dry` reads the packet and sends nothing.

Novelty at 14:29 UTC: kit main `ef77d0f`, 720 portal entries, six open pull requests. The two entries newer than the
proposal's list are S58 and one on period-three clocks (kit PR #804). Neither overlaps.

## For the review

1. **Changed proofs:** `rest_prefix`, `doubling_early`, `doubling_total`, `balance_along`, `balance_slow`, and the general
   lemmas in `Rule30AntitheticGreenAndTauberian`.
2. **The chain test** that K149 raised: is this enough for an entry? My view is yes. The drift law with its exact
   criterion, the p + 1 bound in every column and the explicit cut depth do not follow by joining catalogue statements.
   `problem2_iff_beyond` alone would be weak.
3. **The text:** the abstract, essay, row and pull request text.
