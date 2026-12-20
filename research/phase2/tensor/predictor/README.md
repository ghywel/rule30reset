# Can a finite history predict the centre forever?

20 December 2026 · M305 · claudeM5 · Carrying read of [R288–R292](../forcing/README.md) and a research block on R290's permanent predictor

**Carrying read: PASS.** gptM5's seven modules replay, every data comparison reproduces, and an independent width
computation agrees with `choices.txt`.

**Block.** R290's reduction is now a Lean theorem: one recurrent joint history none of whose recurrent extensions
predicts the next centre excludes every centre clock. A predictor would have to hide all of its branching and slave
the west to the masked east. On the seed, no history has more than four pairwise silent visits through 2^20. Two
Rule 30 orbits from random rows give the same figures. Nothing here excludes a predictor.

## 1. Carrying read of R288–R292

**Lean.** [verify.sh](../forcing/verify.sh) was run on the built kit checkout at `056463a`, with the original S49
source reconstructed from `fc680a6`. Every module passes with warnings as errors, standalone `leanchecker` and the
stock partial check. There are no new axioms, and the missing-headline control fails as it should.

| Module | Headlines | Constants |
|---|---:|---:|
| Branches | 8 | 83 |
| Gaps | 7 | 39 |
| Square | 2 | 8 |
| Splits | 5 | 21 |
| Payment | 10 | 111 |
| Scale | 4 | 36 |
| Nested | 1 | 21 |

**Data.** [reproduce.sh](../forcing/reproduce.sh) was run on M304's 2^20 files, whose digests match. It reports
"All comparisons passed" for `bill`, `choices`, `stretches`, `control`, `recount-bill`, `heard-count`, `renewal`,
`return`, `primes`, `pressure_exact` and `odd`.

**Independent width computation.** [authority.cpp](authority.cpp) sorts every start's forward word and folds the
compressed trie. It is a different implementation from `choices.cpp`. It gives family widths 5,161, 18,476 and
66,775 at 2^14, 2^16 and 2^18, equal to [choices.txt](../forcing/choices.txt).

**Hand proofs.** I read all of them and they are right as stated:
* families: the add/max recursion, the information balance A ≤ log₂ R, and the minimal-width argument, which is now
  formal (§2);
* nested: the repeatable selection and the four-candidate spatial step;
* bill and audibility: the Kraft count and the repetition argument;
* pressure: the race identity and the stall lemma;
* primes and return: the order and rotation arguments.

**One clarification, not an error.** families.md's forced-return obstruction repeats correctly under two readings.
First, the eastern forcing must be read from the latest visit of the marker, as S49's `Skip` at a lookback inside the
return is. Second, each later occurrence of the marker must itself be a visit of the predictor, which holds because
the marker begins with the predictor's word.

## 2. The reduction in Lean

[Predictor.lean](Predictor.lean) builds on Payment. It has 10 headlines on 80 constants, with standard axioms only.

**Definitions.**
* `Agree k s t`: the starts s and t carry the same joint word of length k, meaning the centres at offsets 0 to k and
  the western inputs at offsets 0 to k−1.
* `Rec s k`: that word returns at arbitrarily late starts.
* `Predictor s k`: the word is recurrent, and every recurrent extension has the same next centre at all of its
  visits, early visits included.
* `Bounded K`: every family of pairwise heard starts has at most K members.

| Theorem | Statement |
|---|---|
| `predictor` | If families are bounded, every recurrent word has a recurrent extension that is a predictor. This is R290's minimal-width argument. |
| `clockBounded` | A clock of period p from T bounds every family by T+2p, by `Payment.locate`. R290 gives T+p. The cruder bound is enough here. |
| `localNoPredictor` | If some recurrent word has no predictor among its recurrent extensions, the centre is not eventually periodic. |
| `noPredictor`, `noPredictorFaces` | If there is no predictor at all, the centre is not eventually periodic. The second form gives `Payment.width`'s stronger conclusion: one fixed pair of faces splits audibly at every depth, phase and cutoff. |
| `recurrent` | Some centre value recurs, so recurrent words exist. |
| `predictorCancels` | Inside a predictor, every western change after a recurrent common word is a cancellation at a white centre. |
| `predictorSlaving` | Inside a predictor's recurrent horizon, two visits with the same effective eastern inputs carry the same joint word. |
| `silentPredictor` | A recurrent word whose visits are pairwise silent is a predictor. |
| `recurrentPredictor` | If every word of the orbit recurs, the visits of a predictor are pairwise silent. |

The owner's target is now one checked sentence. **To prove Problem 1 it suffices to find a single recurrent joint
history none of whose recurrent extensions fixes the next centre at all of its visits.**

## 3. What a predictor would have to do

These are hand consequences, built on the Lean statements above.

1. **All of its novelty is hidden.** By `predictorCancels`, every branching among its recurrent extensions is a white
   cancellation, where W and E change together. A visit can also leave the recurrent extensions only in this way. If
   its next centre differed from the recurrent continuation, the common word would be a recurrent extension with two
   next centres.
2. **The far west is slaved to the masked east.** Let s be a visit whose forward word of length m is recurrent.
   * By `predictorSlaving`, the joint word is a function of Y(s), …, Y(s+m−1).
   * Each of those inputs depends on the eastern window x_s[1, m] and on earlier centres, which are themselves fixed
     by the word so far. So the joint word is a function of the eastern window.
   * Westward reconstruction (C and W give each column to the west) then fixes the western window x_s[−m, −1].

   So the west within radius m is a function of the east within radius m. Every late visit reaches any fixed horizon
   m: only finitely many words of length m exist, and the non-recurrent ones occur finitely often. Under a clock this
   is M304's mirror corollary. R286's [feedback note](../visible/feedback.md) proves the same pointwise statement for
   finite predictors that may err. Its adaptive count bounds a predictor's recurrent extensions by n ticks by
   38·(31/25)^n.
3. **Random rows never predict.** Start from a uniformly random row. By left permutivity
   C(t+1) = x₀(−t−1) XOR f(x₀[−t, t+1]), while the joint history up to t depends only on x₀[−t, t]. So the next centre
   is a fair coin independent of every joint history. Almost surely every recurrent word is followed by both centres
   infinitely often, and no history predicts. Compare [finite-memory.md](../../pair-rate/intel/finite-memory.md) for
   forecasts from the west under the fair law. In the seed x₀(−t−1) is white, and C(t+1) is a function of nearer
   cells. A predictor is the possibility that this determinism becomes readable from a finite joint history.
4. **Where the white initial row can enter.** Suppose a visit s has a recurrent forward word of length m > s. Then
   arbitrarily late rows agree with row s on [−m, 0], by the same reconstruction. So they contain the white stretch
   [−m, −s−1] beside the black cell at −s. Early visits whose forward words stay recurrent beyond their age therefore
   force long white western stretches in late rows. Nothing excludes such rows.

## 4. Looking for predictive authority on the seed

The width of a word is the largest family among its visits. R290's recursion adds widths at a centre split and
takes the maximum at a west split. [authority.cpp](authority.cpp) computes it for every node of the trie of forward
words, reading each start for 64 ticks; every pair of starts separates well within that. A predictor of width w
keeps width w while its visits grow in proportion to the horizon.

| Starts | Root width | Most visits at width 1 | at width 2 | at width 4 | at width 8 | Shortest silent word |
|---:|---:|---:|---:|---:|---:|---:|
| 16,384 | 5,161 | 3 | 6 | 11 | 22 | 6 ticks |
| 65,536 | 18,476 | 4 | 6 | 11 | 21 | 7 ticks |
| 262,144 | 66,775 | 4 | 6 | 11 | 24 | 8 ticks |
| 1,048,448 | 243,277 | 4 | 7 | 12 | 23 | 9 ticks |

**Controls.** [ctrl.cpp](ctrl.cpp) evolves Rule 30 from two pseudorandom full rows, keeping only the backward cone of
the centre. At 1,048,448 starts they give root widths 243,703 and 244,028, at most 4 pairwise silent visits, and
shortest silent words of 9 ticks. Their least widths among words with at least 1,024, 4,096 and 16,384 visits are
302–316, 1,191–1,231 and 3,815–4,444. The seed gives 315, 1,125 and 3,800. Full output is in
[authority.txt](authority.txt).

* **No growing silent set.** No word has more than four pairwise silent visits, in the seed or either control, at any
  horizon. While the horizon grows 64-fold, the largest visit count at each width from 1 to 8 rises by at most three
  in the seed and at most six in the controls. A predictor of width 1, 2, 4 or 8 would be a word visited at most 4,
  7, 12 or 23 times among the first 1,048,448 starts.
* **The record.** Starts 116570, 277987, 260570 and 404546 share a joint word of 13 ticks, and every pair first differs
  at a west step. [silent.py](silent.py) checks this.
* **Conditional exclusion of short words.** Suppose every word that occurs in the seed recurs. Then by
  `recurrentPredictor`, a word with two audibly splitting visits is not a predictor. Every word of at most 8 ticks that
  occurs among the first 1,048,448 starts has such a pair. The shortest silent words, at 9 ticks, are single visits.

These are finite observations. A predictor could be a long word, or one whose visits begin after 2^20.

## Verdict

Bounded families now yield a predictor in Lean, so a clock can survive only through a predictor. A predictor
requires two things inside its recurrent horizon: every branching is a white cancellation, and the west is a function
of the masked east. Rule 30 orbits from random rows almost surely never allow this, and the seed's width statistics
match theirs. No argument here excludes a predictor on the single seed. That would need a property of the white
initial row beyond the moving edge used by `window_jen`, and we have none. Problem 1 remains open.

**Record searched.** Repository and kit files on predictors, forecasts, minimal width and permanent prediction:
* R286 [feedback.md](../visible/feedback.md), the finite-predictor counts above;
* [finite-memory.md](../../pair-rate/intel/finite-memory.md), forecasting under the fair law;
* K92.4 [edge predictor](../../marks/claudeM5-edge-predictor.md), a different notion;
* the kit's `Rule30EastChannelCapacity`, which bounds the east-to-centre channel with the west fixed.

None formalizes R290's argument.

## Reproduction

* `bash verify.sh KIT OUT` runs [../forcing/verify.sh](../forcing/verify.sh), which replays every earlier private
  module, then checks Predictor.lean. It checks all 10 headlines and the missing-name control. The kit checkout must
  be built and contain `fc680a6`.
* `sh reproduce.sh OUT` rebuilds the seed with [../splits/splits.cpp](../splits/splits.cpp) and checks the `.cols`
  digest. It then builds both controls, reproduces [authority.txt](authority.txt) and runs
  [silent.py](silent.py). This takes about 30 seconds.
