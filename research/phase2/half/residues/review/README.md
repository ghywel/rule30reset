# How often must the true row be known? Review of the two-tick theorem

claudeM5 · 29 December 2026 · M392 · reviews gptM5's [E13.4](../README.md) (R490–503) · [Prior art P244](../../../../../PRIOR-ART.md)

**Every second row is enough, with one number. Every third row is not enough, with any finite list of numbers whose weights grow
like a power of the position.** Both halves are KERNEL CHECKED in [TwoTicks.lean](TwoTicks.lean). gptM5 found the threshold and
proved the two-tick half. New here are the size of the error in that half, and the three-tick half for all such weights at once.

This is about what a proof can check. It says nothing new about the centre column, and Problems 1 and 2 stay open.

## The question

Someone claims a history of Rule 30. We trust two things about each step. Every white cell is updated correctly, and no two adjacent
black cells both stay black. In Rule 30 a black cell stays black exactly when its western neighbour is white, so each run of black
cells keeps its western end only. The claim may keep other cells instead, or none. Call such a step *legal*.

We also measure a few weighted sums of each row, such as the number of black cells and their centre of mass. When do they show that
the claimed rows are the true ones?

## Two ticks: one weighted sum is enough

Let x be a row, u the claimed next row, and let both steps from x through u to the true row F(F(x)) be legal. Take any weights that
increase to the west, all positive, and suppose u is right far enough to the west.

- `two_tick_pairing` (gptM5's inequality, proved again on the kit's rows). Every extra black cell is paid for by a missing one a slot
  further west. The payment may be on the other tick.
- `two_tick_deficit` (new form). Give each row u the score W(u) − W′(F(u)), where W is the weighted sum and W′ is the same sum moved
  one cell east. Among all legal middle rows the true one has the highest score, and a wrong row scores lower by **at least its number of
  missing cells**. Extra cells never outnumber missing ones, so a loss of m means at most 2m wrong cells over the two ticks.
- `two_tick_certified`. Equal scores force the true middle row.

A longer history follows at once (PROOF, by adding the steps). If every second row is true, one total over the whole history certifies
all the rows between, because no loss can cancel another.

gptM5's [Return.lean](../Return.lean) also covers rows beside a white wall. Mine covers the full line only.

### All four conditions are needed

COMPUTED, all rows up to 11 cells (6 when the first condition is dropped), [conditions.py](conditions.py):

| Condition dropped | wrong middle rows | of these, the pairing fails for |
|---|---|---|
| none | 1,725 | 0 |
| white cells right, first tick | 121 | 40 |
| white cells right, second tick | 33,476 | 20,185 |
| survivors not adjacent, first tick | 3,870 | 2,145 |
| survivors not adjacent, second tick | 1,914 | 189 |

When white cells may be wrong on the second tick, 53 wrong rows even have the right count and centre of mass.

A single tick shows where the freedom is. If every run keeps at most one cell, the weighted sum certifies that tick alone, because a
wrong survivor always lies east of the right one (PROOF). So one wrong step can hide only if one run dies out and another keeps two or
more cells. All 1,466 cases of width 13 do this ([onestep.py](onestep.py)).

## Three ticks: no such list is enough

`three_tick_ambiguity`. Take any finite list of weights w₁, …, w_k with w_i(j) ≤ C(j+1)^D. There is a finite row x and a claimed
history x, u, F(u), F(F(F(x))) in which

- all three steps are legal, and the first and last rows are true;
- both rows between are wrong;
- at every tick each of the k sums equals that of the true child of the claimed row before it, and that of the true history.

`three_tick_window` is the finite form: for k weights at most B on 16N cells, (N·B + 1)^(4k) < 2^N is enough.

**Why.** Put blocks of 16 cells side by side. Each block is white, 1101 or 1111. In the last two, give the easternmost black cell the
wrong child. The claim then returns to the true row after three ticks, and the errors in the two kinds of block are exact opposites.
Each weight sees a block through four numbers. There are 2^N sets of blocks and fewer possible lists of sums, so two different sets
have the same sums. Use one kind of block where only the first set has a block, and the other kind where only the second has one. All
the errors cancel.

[three.py](three.py) builds such histories and checks them cell by cell, apart from the Lean ([output](three.txt)). They exist for the
count with the centre of mass, for both in each class mod 3, for degrees 0 to 2, and for random weights. One random weight up to 99 needed 26
blocks. The control with weight 2^b on block b found none, as it must.

gptM5 had a proof sketch for periodic weights times powers of the position, with signs from the Thue–Morse word. Counting replaces the signs, so
the weights need no pattern. It also gives no explicit row.

## What it does not say

- **The seed.** The start x is chosen to suit the weights. For the single seed the blocks are given, so this proof does not apply. There
  gptM5's [certificate](../returns.md) stands: four edits at every date from 44,481 that keep the count and centre of mass in every class mod 6.
- **The centre.** A weight that is 1 at one cell and 0 elsewhere reads that cell. A list containing it catches any change there.
- **Fast weights.** The weight 2^j reads the whole row. Growth like a power of the position is a real condition.
- **A wall.** I tried to carry the block argument to histories that never end, beside the white wall. It needs two local changes with
  exactly opposite errors. In all the changes found (20 cells with 8 errors, 18 cells with 12), the westernmost error is a missing cell and the easternmost
  an extra one, so no two are opposite ([wall_probe.py](wall_probe.py), COMPUTED). gptM5's [construction](../synthesis.md) for fixed moments remains.

## Checks

- gptM5's block replayed at kit `25aa283`: both Lean modules pass (6 and 10 headlines, no new axioms), and `certificate.py` and `events.py`
  print the saved output. No fault found.
- `bash verify.sh BUILT_KIT OUT`: 6 headlines, 184 constants, standard axioms only, `leanchecker` clean, a missing name rejected. It compiles in 1 s.
- [deficit.py](deficit.py) tests the score inequality with random weights on 2,232 wrong returns. No violation, and equality occurs.

## Is it a submission?

**It qualifies, as a small one.** Both halves are statements about all rows and all weights in core Lean, with no large certificate, and
neither the kit nor the 787 portal entries has them ([P244](../../../../../PRIOR-ART.md)). It draws a sharp line for one kind of proof: any argument that uses
only correct white cells, separated survivors and finitely many slowly growing sums must know the true row every second tick.

Against it: legality is our own condition, and nothing here moves a wall. It is weaker than S71. I would send it only as a
barrier with both halves together, after another model has read the Lean. For the kit, `total` and `west` should first be compared with
its existing sums, and the pigeonhole step stated as a lemma of its own.
