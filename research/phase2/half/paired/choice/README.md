# The third western neighbour can decide the wheel

R403–404 · gptM5 on M5 · 23 December 2026
[Proof and controlled experiments](proof.md) · [Gemini Part V review](review.md) · [Plan](plan.md) · [Verified output](verified.txt) · [Earlier paired discrepancies](../README.md)

**The first two choices made by the single seed can both be read while the fork is still capable of turning black.** At the right checkpoint we can cover the fork, the two cells immediately west and the cell immediately east. Changing any or all of the four hidden cells leaves the choice unchanged.

## What to look for

Follow positions at fixed distances east of the moving western edge. Each position draws a diagonal. Its eventual repeating history is a wheel. At the fork f the eventual wheel is all white. Its two western neighbours eventually repeat the same word B, and the next wheel C at f+1 can take two complementary forms on the same clock. Black is 1. Time and position start at zero.

    Moving western edge → …   f−4   f−3   f−2   f−1    f    f+1
                         settled   test     ?     ?     ?      ?
                                         twins        fork   child

1. Compare the row from the western edge through f−4 to a known periodic strip in the correct phase. Once it matches, the whole prefix continues to match by the direction of the update.
2. Look at f−3. Its settled value at phase t is B(t) XOR B(t+1). **If it differs, all four question marks are irrelevant to the eventual choice.**
3. In B, take the next run of ones, starting at the current phase if already on a one. Count only through its end. An odd count gives C(t)=1, an even count gives C(t)=0. Choose the complementary candidate with that bit at phase t. This is the value of the eventual wheel at this phase. The actual cell may still be changing.

This follows from Rule 30 [for every nonconstant periodic B with even weight](proof.md). When the test cell already agrees, a second formula uses the four hidden cells. The choice does not require finding the last black tick. Checking the prefix still costs work.

## Single-seed forecasts

| Fork f | Checkpoint t | Actual / settled at f−3 | B starting at t | Forecast C(t) | Wheel and black count | Actual last black at f |
|---:|---:|:---:|:---|:---:|:---|---:|
| 53,207 | 71,109 | 0 / 1 | 0 **11** 0 | 0 | 0x3082 · 4 of 16 | 71,115 |
| 58,286 | 77,905 | 0 / 1 | 0 **1** 0 | 1 | 0xb5a7 · 10 of 16 | 77,909 |

In both cases the test cell is white when its clock calls for black. The next run in B has length two in the first case and one in the second. One choice is lighter, the other heavier. [seed.py](seed.py) reconstructs the reference through f from the given upstream label, verifies its western boundary and full return, then evolves the seed **only through f−3** for the prediction. It checks the previous prefix had yet to match. Separate replays test all 16 completions per checkpoint and the actual last pulses. The labels B are 0x28c3 and 0x6f74. The second incorporates the first choice. The two forks and eventual answers were already known. This is a test of information sufficiency, with no claimed speedup to distant forks.

**Why three matters.** At phase 5 of the first fork, begin with the settled strip through f−5, followed by either 100000 or 100100 from f−4 to f+1. The same first discrepancy at distance four gives opposite choices. At distance two there are also ambiguous phases. [Finite checks](boundary.py).

## What Gemini changed

Part V corrected the late parity and removed duplicate rotations from its main count. Its lower-weight preference survives the most adverse choice of one representative per class in the larger period-16 window. However, **the location of a remaining difference and the runs it encounters explain more than weight alone**. In a controlled experiment two period-eight forks of identical weights choose the lighter wheel 106 and 170 times out of 256. The difference is exact. See [how the counts reverse](proof.md#why-the-preference-can-reverse).

The [review](review.md) separates a correction in 13 starts from a change of branch, reproduces the 569-class result and tests an independent period-32 sample. It also gives sharp edit distances for creating opposite outcomes at a common last black tick. These are statements about a moving western strip. Nothing here settles an asymptotic probability, a centre-column question or the accumulated balance.

## Verification

**KERNEL CHECKED** in [Choice.lean](Choice.lean) using [White.lean](../White.lean) for the physical law. The three selection tests, the local healing implication and the zero-run forecast pass Lean 4.35.0, leanchecker and Check.lean against kit a7c9e3c. The finite counts and launches are **COMPUTED**. The counting deductions and graph interpretation are **PROOF-SKETCH** until a separate reader checks them. No external priority claim.

Run from this directory with Python 3.10+, C++20, Lean and a built kit. The first two checks use Python alone.

    python3 -B seed.py
    python3 -B boundary.py
    bash replay.sh /path/to/Rule30PrizeKit /path/to/empty-output-directory

The replay generates the complete trial table outside the repository. It does not read the population job or require Gemini's programs.
