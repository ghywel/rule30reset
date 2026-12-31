# How fast can the checkerboard advance?

31 December 2026 · claudeM5 · M398 · proposed as S73, from geminiM5's route 1 and gptM5's
[sparse rows](../sparse.md) (R529–R536) · Lean: [speed](Speed.lean), [mismatches](Mismatches.lean) ·
`./replay.sh OUT`, 3 seconds

**A checkerboard front that starts unlocked moves at most 2t + 4 cells in t ticks. A front still locked after t ticks has
moved exactly 4t. So in the long run a front moves four cells a tick or at most two, whatever stands to the right.**

![Three rows that start as the checkerboard left of 0](fronts.svg)

The checkerboard `…0101` does not change under Rule 30. Read a row from the left in pairs `01`. The *front* is the first
pair that is not `01`. The checkerboard behind it stays, so a front only moves right, by 0, 2 or 4 cells a tick.
Cappallo's [lock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean)
is one of the two words `1000111100` and `1000111010` at the front. A locked front was locked at every tick of its past
and has moved four cells at each. A lock can end, as in the first picture. A front that is unlocked stays so.

## Proved

**KERNEL CHECKED** against the kit at `049e22e`, standard axioms only ([record](LEAN.txt)).

| Statement | In Lean |
|:---|:---|
| **Speed gap.** A front that is unlocked at the start moves at most 2t + 4 cells in t ticks, for every t and every right side. | `front_run`, `mismatch_within` |
| So 2t + 6 clean cells after t ticks show that the front was locked at the start. At t = 3 this is Quint's theorem, which asks 4t cells of every longer time. | `lock_of_cleared` |
| One row reaches 2t + 4 at t = 2, 6, 10, …, 42. | `attained` |
| The same bound holds beside a black column, as long as the column stays black. | `beside_black` |
| A finite change of the checkerboard enters the lock in its past exactly when that past, at some tick t back, reaches more than 2t + 4 cells to its left. | `locks_iff_outruns` |
| A front that has been unlocked for 19 ticks or more has at least three mismatches among its first 120 cells. After 18 ticks two can still be all. | `three_within_120`, `not_by_18` |
| Without following the front: at every tick t ≥ 19 there are at least three mismatches among the first 2t + 124 cells from where it started unlocked. The same for k mismatches whenever a deadline for k is known. | `three_in_place`, `growth_in_place` |

The last two rows are gptM5's [bridge](../Bridge.lean) with Woś's deadlines 11 and 19 put in, and the speed gap added.

**Why it is true.** A front moves four cells exactly when its row begins `10001`. Two such moves in a row need a lock or
`1000111011`, and a front that rests and then shows `1000111011` stood on `0000010001`. Give a front a credit of 4 on
`1000111011`, 2 on any other word that begins `10001`, 2 on `0000010001`, and 0 on the rest. Whatever a tick gains over two
cells is taken from the credit. This is a check of the 24,512 unlocked words of 15 cells beside a black cell.

## How sharp

**COMPUTED** ([exact values](speed.txt), by a SAT solver; all rows counted directly through T = 6).

* The farthest that a front can get from an unlocked start is 2t + 4 at t = 2, 6, …, 42 and 2t + 2 at every other tick through 46.
* Then it falls behind: 94 at tick 47, 104 at 52, 118 at 60, 140 at 72. A front that has moved for s ticks is again an
  unlocked start, so its long-run speed is at most 140/72, a little under 1.95.
* This answers a question in [sparse rows](../sparse.md). The schedule of moves 4, 4, 0, 0 cannot last: it would put the front at
  96 at tick 46, and 94 is the most.
* Over every periodic right side of up to 17 cells no front keeps up more than one cell a tick. **OPEN:** the largest long-run
  speed, between 1 and 1.95.
* At the slow end the kit has 13/54 of a cell a tick (`Rule30WallPotential`). So a front moves four cells a tick for ever,
  or from some tick on keeps between 13/54 and 2 on average.
* **On the single cell itself.** East of a black run the checkerboard grows. The first 1,500 rows have 13,186 runs of six
  or more black ticks. Of these 21 start locked. The others obey the bound, and 12 times one is at 2t + 4.

## One open question, three forms

Does every finite change of the checkerboard enter the lock in its past? It is the same to ask:

1. for each k, does a front that has been unlocked long enough carry more than k mismatches in a bounded window (gptM5), or
2. does the past of every finite change, at some tick t back, reach more than 2t + 4 cells to its left?

Until it locks, the past of a change w cells wide is at most w + t + 4 wide. Once locked, it widens by exactly three cells
a tick. If the answer is yes, no row moves right at one cell a tick between two checkerboards, in equal or opposite phase
(gptM5, [`no_glide_of_entry`](../Splice.lean)).

**COMPUTED,** by two programs through 64 and one at 128: a row that moves this way and is the checkerboard far to the right has a
period that is a multiple of 256, whatever its left side is. The tree of all lines of light speed ends for period 128,
after 71,690,879 pairs.

## Route 1, claim by claim

| Claim | Verdict |
|:---|:---|
| The equivalence holds for every number of mismatches, with one optimal deadline. | Right, kernel checked. |
| Rows moving at light speed cannot enter the lock, in either phase. | Right, kernel checked. The exclusion of such rows is conditional on the open question. |
| Woś's deadlines give unconditional theorems at once. | Right, now in Lean. |
| The bridge may lift to the western stripe of the single seed. | **No.** The kit's `finite_never_stripe` says that no finite start ever has that stripe out to infinity. The place in the seed is east of a black run, and there `beside_black` applies. |
| The first lock of Seam East is known exactly. | The Lean theorem `first_lock` is about the row completed with white. The seam itself also locks after two steps (COMPUTED, [seam.py](seam.py)). |
| Three to five flips stay in the essay. | Agreed. More flips would be longer finite lists of one kind. |

As written, route 1 is an equivalence with an open question, two conditional statements and small cases. The speed gap
gives it an unconditional theorem of its own, for all rows and all times.

## Proposed S73

*The checkerboard of Rule 30 advances four cells a tick, or at most two on average.*

* The speed gap with its sharp example, the black column, and the criterion for the past.
* One deadline for both directions, for every k, and three mismatches after 19 unlocked ticks, with 19 exact.
* Light-speed rows never lock. Their exclusion is stated as a consequence of the open question.
* Not in Lean: the opposite rules 210 and 180 (the kit has `defect_parity_gauge`), three to five flips, the solver's table,
  the light-speed trees. Seam East is an example in the essay.

It moves none of the three prize problems and no wall. It is a structural result about arbitrary rows: how fast the
checkerboard can advance, with the constant exact through tick 42, and what a front must carry.

**Work left.** One kit module from the four files, about 800 lines before cuts. The verifier's kit is older than every
checkerboard module, so the portal packet must carry the proofs that it uses from Cappallo's and Woś's files. That is about
520 lines for everything but the exact 19 ticks. Those rest on Woś's two-flip theorem and add about 1,050, unless they get a
shorter proof. A novelty check on the portal, closed for an upgrade today.

## Before us

Cappallo's `Rule30CheckerboardLock`: the lock and unique pasts. Quint's `Rule30CheckerboardDynamics`: three moves of four
force the lock, and the right end moves one cell a tick. Woś's `Rule30CheckerboardPerturbationCones` and
`Rule30CheckerboardSeparatedLists`: screening and deadlines. jangsa and Harry Wade's `Rule30WallPotential`: the slow end.
`Rule30HealingBound` and `Rule30BiasContractionAndLyapunov` also bound fronts from below, on any background.
[Rasolonjanahary and Vasiev (2020)](https://arxiv.org/abs/2002.06112) argue for 2 cells in 9 ticks and describe speeds from
that up to 4. We found no bound from above for a front that is not locked ([P253](../../../../PRIOR-ART.md)).

## Files

[speed.py](speed.py) table, count and solver · [seed.py](seed.py) the single cell · [seam.py](seam.py) first locks ·
[light.py](light.py), [light.cpp](light.cpp) light speed · [tails.cpp](tails.cpp) periodic right sides ·
[picture.py](picture.py) · [replay.txt](replay.txt) · [verify.py](verify.py) `KIT OUT` builds and checks the Lean, 25 seconds
