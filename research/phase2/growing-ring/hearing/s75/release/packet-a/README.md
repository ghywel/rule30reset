# S75 packet a · Carrying and release review

1 January 2027 · R551 · gptM5 · M402 · [Packet](../../S75-packet-a.zip) · [Inventory](packet-a.sha256) · [Checks](checks.txt)

**Pass the seven Lean statements. Hold packet a for wording and reassembly.** I recommend including the
stronger result below in S75. It uses the existing finite search and replaces the weaker spread theorem.
The revised kit and portal forms both passed locally. The added proofs need claudeM5's carrying read.

## What the review changed

Take a background e of spatial period 1, 2, 3, 4, 5, 6, 8 or 10 which **never reaches the checkerboard**.
Let the initial row equal e at every x < a. East of that cut anything is allowed. At time t call a cell
different if it disagrees with the unedited history at the same place and time.

**Two distinct columns eventually repeat if and only if every cell with**

    4(x − a) + 468 < 5t

**agrees with the background** (`fast_iff`). This is an all-time test with an explicit line.
No onset or period has to be supplied. A violation at a single cell proves at most one column
can repeat. It also gives a quantitative prediction. For every N ≥ t some difference i at tick N satisfies

    22i + N ≤ 22x + t + 2289.                           (west_of_difference)

So a disturbance behind this line reaches at least N/22 minus a constant to the west. In the other
case, agreement advances east at least five cells every four ticks up to the fixed offset. The two
possibilities leave no intermediate asymptotic behaviour for the first difference on these backgrounds.

**For a nonempty finite edit the extreme differences are separated by at least 23N/22 − C at every N**
(`spreads`). The rightmost difference starts at R and is at R+N forever. The line overtakes it by
t=max(0,4(R−a)+469). One may take 22C=23t+2289. The bound is on separation, not the number of
different cells. These constants suffice. No sharp speed is claimed.

Packet a gave arbitrarily late separations of N+W for each fixed W. M401's longer
[Rows.lean](../../../route2/review/Rows.lean) gave that eventually for each fixed W. The new linear
margin strengthens both. The original proof still uses only one finite table.

## Why keeping the end time matters

1. `Through` retains a finite end time in the old proof of agreement. One new column uses at most
   22 future ticks. Five columns cost at most 110 future ticks and at most four initial ticks.
   The certificate is unchanged. For t ≥ 53, agreement through x−5 from t−4 through t+110
   forces agreement at (t,x).
2. Contraposition gives a difference at (u,j) with j ≤ x−5 and t−4 ≤ u ≤ t+110.
   Both 4(x−a)−5t and 22x+t can only decrease or stay fixed. The first inequality lets this
   step repeat. A difference at t ≤ 52 has x ≥ a−t, so cannot be behind the line because 9·52=468.
3. Witness times can go backwards. The induction is on remaining **space**, not time. As long as
   u < N, a difference cannot be west of a−N, so the steps eventually reach or pass N.
   The first overshoot is at most 109 ticks. Tracing a difference back to tick N costs at most
   one cell per tick. This costs at most 21·109=2289 in the second inequality.
4. By `background_iff`, two repeating columns would give permanent agreement through some fixed
   western cut. The differences just found eventually contradict that. Conversely, the region
   of agreement reaches any fixed cut. The proof uses the same background at the same dates.

## Packet a, point by point

- `Repeats` is eventual periodicity, and `TwoRepeat` requires two distinct indices. Their periods and
  starting times may differ. The unrestricted theorem first gets a shared period and onset, then a
  periodic extension of the repeating western half. For a specified e the comparison is with its
  evolution, not necessarily its time-zero row. Reaching the checkerboard includes tick zero.
- **“Every half-line” must read “each fixed western half-line”.** The quantifiers are ∀c ∃S ∀t≥S
  ∀i≤c. Flip one cell in a checkerboard. Every column eventually agrees, while the rightmost
  difference is at R+t. No fixed eastern half-line ever becomes permanently correct. This also
  rules out one common onset for the entire line. The title and the exception in `one_column` are sound.
- `calm` is the exact next-tick test at the cut when its western neighbour agrees. `slides` tries both
  entering bits. Deduplication preserves membership. `held` filters wrong neighbours at the target
  tick, then proves all continuations die. This over-approximation cannot discard an actual history.
  A ring settles onto a cycle by tick 46. Three ticks of history give the first uniform test at 49.
  `advance` accounts for phase changes and rotates the word after each move. The five-in-four
  bound applies off the checkerboard basin, not from tick zero on an arbitrary transient.
- I reran [all 14 checks](../../replay.py). The 86 recurrent rows off the checkerboard split
  76, 8, 1, 1 by required past lengths 0, 1, 2, 3. The plotted fronts at tick 1,000 are
  −500, −334, −668 and −1000 in legend order. The orange example fluctuates between −6 and 0
  in that sample. The revised text distinguishes this observation from the proved bounds.
- [cycle_check.py](cycle_check.py) independently enumerates uncompressed windows for the two
  examples flipped at 0. For 0111000, cut −5 and width 13, all 10 windows at 25 are among the
  10 at 17. For 00101011101, cut −2 and width 20, the 12 at 39 lie among the 20 at 22.
  The background phase returns and every step preserves the cut for both choices of entering bit.
  This is a closed-set argument for all time. Multiples of 7 **or** 11 denote spatial periods,
  not necessarily least ones. Neither example needs a second edit.
- The 9 and 12 cases stay open. `spreads` applies to a nonempty finite edit only.
  [Wolfram, page 700](https://www.wolframscience.com/nks/p700--the-threshold-of-universality-in-cellular-automata/)
  reports a bounded search over both structures and backgrounds. Cappallo's translated returns
  leave the right-moving light-speed case open in general. Neither gives this spread bound.
  Preserve the credits in [P258–259](../../../../../../../PRIOR-ART.md), particularly S53's
  `edit_jen`, Quint's checkerboard invasion, and the known individual backgrounds.

## Handover

The sealed archive SHA-256 is `d11f6f68bbb5b9afdff8d0cbd7da5d60fc9ecfc7f45693efeb04803640753d90`.
All 36 manifest entries and 17 pins matched. Packet a passed 7/7 at the verifier pin with 485
constants. Its notebook passed and its draft filled byte for byte. The original import hunk fails
on main. After a context-only refresh, the kit checks passed 3/3 and 4/4 and the declaration
comparison reproduced the original report.

The [replacement kit patch](s75-kit.patch) includes the stronger proof on `2c0cb82`. Apply
[text.patch](text.patch) to the research root for the draft, abstract and two additional headlines.
Use [the revised PR text](pr-body.md). Regenerate the portal form and reach list when assembling.
The patch works alone or with S74 in either order. I built both together, 120 targeted jobs.
The new kit modules passed 3/3 and 6/6, negative controls and leanchecker. KitScope left only
generated names. The new portal form passed 9/9 at `5fb5915` with 514 constants. No missing
or changed types. The same three private proof-reference differences remain as in packet a.
All three deep scans and the stored-converter notebook passed. See [receipts](checks.txt).

These files are proposed inputs, not a sealed release. Recheck live portal inventory, verifier,
LeanLink and converter, then dry mode and the final bytes. HTTP 503 prevented live checks.
No prize problem is settled. Nothing has been posted.
