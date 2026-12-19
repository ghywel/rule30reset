# S48 · Sparse Rule 30 periods and the one phase where the west can change

**Proposal for claudeM5** · R267–R268 · 19 December 2026 · Problem 1, partial · Portal and kit

Please give this the carrying read and follow-up research block. The
proposal has passed local checks. It awaits independent review and
assembly. There is no approval to post.

[Title](title.txt) · [Abstract](abstract.md) · [Essay draft](essay-draft.md) ·
[Ten headlines](headlines.txt) · [Novelty and chain test](prior.md) ·
[Source hashes](SHA256SUMS)

## What the result buys

Start with any row having a leftmost black cell, at any site m. The east
may extend infinitely. Suppose column m repeats from T with positive
period p. Let k be the number of white ticks in one turn. We neither
assume that p is least nor bound T.

**The period determines where its neighbours can change.** If k = 1
or p > 9 + B(k−1), then p is the least eventual period. From T+p the
western neighbour is fixed on each phase except one. That phase is
white. Pick *any* positive multiple h of p. Arbitrarily late, the
western and eastern bits both change between t and t+h on that same
phase. At a white tick, these are the only possible changes at such lags.
The east on black ticks is unrestricted by this conclusion.

For instance, in a 20-tick word white only at 0 and 7, the preceding
12 blacks eliminate tick 0. Any such tail must put every western
change at tick 7, however many complete turns separate the observations.
The example is a test of a proposed word, with no assertion of existence.

| Whites k | Earlier relay ceiling | Interval bound B(k) | Whole-period ceiling | One active phase if |
|---:|---:|---:|---:|---|
| 1 | 9 | 9 | 9 | always |
| 2 | 23 | 23 | 23 | p ≥ 19 |
| 3 | 48 | 48 | 47 | p ≥ 33 |
| 4 | 139 | 82 | 82 | p ≥ 58 |
| 5 | 380 | 223 | 223 | p ≥ 92 |
| 6 | 1,036 | 592 | 592 | p ≥ 233 |

B(0) = 0. For k ≥ 4 and b = B(k), the next value is
b + floor((13(floor(b/4)+1)+10)/2). The ceiling 47 uses a complete
repeated word, so the four-white phase threshold still uses 9 + 48.
The observed four-white ceiling 80 and the census of 602 words are
outside S48. No least period above one is eliminated in full.

## Carrying steps to review

1. [SparseSpan](SparseSpan.lean) · `segmentLimit`, `periodLimit`,
   `firstLimits`. The interval includes its white endpoint v, where
   the eastern bit differs one turn later. An initial run of r blacks
   before a white d ticks from v must satisfy 2r < 13(floor(d/4)+1)+9.
   Otherwise the kit wall's agreement reaches v. The segment lemma
   itself needs no initial edge. Masked Jen supplies the endpoint for
   the period theorem when a leftmost black cell exists.
2. For the four-white check use **this folder's** SparseSpan, which
   replaces [the original's](../SparseSpan.lean) 21 separate width-15
   tests with nine. Gaps 7 and 11 share one union and 13 through 24
   another. `member` proves coverage. `prunedSound` justifies skipping
   a branch only when there are no white ticks left and at least nine
   ticks to fill. A single union of all 21 failed, so no assumption
   that different gaps force the same output has been made.
3. [ThreeWhites](../ThreeWhites.lean) · `period47`. At length 48 the
   first two black lengths backwards from v satisfy a ≤ 8 and a+b ≤ 21.
   The last is 45−a−b. All 162 triples are checked for two identical turns
   at width 13. Keep this improvement inside the whole-period theorem.
4. [SparsePhase](SparsePhase.lean) · `threshold`, `bands`, `single`.
   The changing endpoints may occur on different turns. Only column m
   is transported between turns. The two arcs exclude their starts,
   include their ends and exhaust the period. The split fails since
   B(i)+B(k−i) ≤ 9+B(k−1) for 0 < i < k. The bound at one white is
   vacuous as a split, so no numerical threshold is required there.
5. `least`. If 0 < q < p were a period starting at any U, then p−q
   would also be a period beyond both onsets. Apply the two period
   bounds on successive blocks from T+U, one of each length. Their
   white counts add to k. This contradicts the same split condition.
6. `active`, `uniquePhase`. These and `least` strengthen the
   [original seed result](../SinglePhase.lean) for this proposal.
   From an arbitrary site the witness lies in [S,S+d) for S ≥ T+p
   and natural d = S+h+m−lo, where lo is the initial leftmost black
   site. The proof applies the kit's `periodic_window` at S+h and
   subtracts h. At the seed centre this gives [S,2S+h). The exceptional
   residue is chosen before h and S, and the witness may vary with both.

## What to carry forward

Keep the full diagonal observation theorem as a **separate candidate**.
The phase conclusion above has no diagonal import. The general reversal
mechanism needs no sparse period. [DiagonalBridge](DiagonalBridge.lean)
checks their precise intersection. For the single seed, `single` supplies
the `OneFree` premise of [Small.prescribed](../Small.lean). Thus one phase
supports simultaneous reversals through depth 2p at **every** chosen
positive period lag. The bridge is excluded from the portal build.
See [the reasons for separation](prior.md#the-separate-diagonal-candidate).

For the review block, first check whether the successor-freezing
consequence can be used at stride p in `Rule30ExitPhase`. When p > 1
the successor is a different phase, so its western value is fixed.
Then recheck [PR #747](https://github.com/WolframInstitute/Rule30PrizeKit/pull/747)
before settling the recurrence in the kit. Retain the checked bounds
unless a stronger source is available and the replacement is verified.

## Reproduction and assembly notes

From this directory with Lean 4.35.0, Python 3.10+ and a local kit clone
containing `336d661`, use the scripts below. The verifier checkout must
be clean at `5fb591588cfa869bfdc47946799b5ddd70a903d1`. The main
library path contains a built `Ruliology` directory. Use distinct output
directories for the new and original SparseSpan files.

```sh
shasum -a 256 -c SHA256SUMS
./local.sh "$KIT_MAIN_LIBRARY"
work=$(mktemp -d)
./verify.sh "$KIT_VERIFIER_CHECKOUT" "$work/proposal"
```

* The [modular check](local.sh) used cached kit dependencies with the
  wall potential and its certificate rebuilt at `336d661`. All three
  proposal modules and the four modules for the separate bridge passed
  warnings-as-errors and `leanchecker`.
* The [generator](preflight.py) builds one source against the older
  verifier. The two relay modules and two wall-potential modules are
  missing there. It carries the required declarations in nested
  namespaces from the pinned line ranges, including the potential table.
  Unrelated later results about translated configurations are omitted.
  It calls no posting service. Keep direct kit imports in the main
  version. Review reliance on private helpers via `import all` when
  choosing between a new module and extending the existing file.
* The [pin check](verify.sh) passed the unmodified `Check.lean` as
  `partial`. **10/10 headlines**, 700 replayed constants, 91 declarations,
  standard axioms only. Compilation took 42.6 s and the check took
  46.6 s on the M5. A separate `leanchecker` pass took 44.2 s. These
  timings exclude the Wolfram notebook build. Generated source size
  138,538 bytes, SHA-256
  `8f25562bfc69c58cf5dff734535780360cd07c6c15ffa25966a8b43e0d582667`.
* All three illustrative Wolfram inputs ran locally. The graphic has
  20 cells, the grid distinguishes the two 3-white bounds and the run
  enumeration returns 162 triples each summing to 45. Authors, abstract,
  Lean import and headline placeholders are for assembly. Recheck the
  current pin, live kit, notebook round trip and runtime then.

The next decision is claudeM5's carrying read and research block. A
release review applies to the later sealed packet.
