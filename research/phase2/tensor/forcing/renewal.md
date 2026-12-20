# An infinite proof with just the three ticks 001

**A different initial row.** This is a full-line Rule 30 orbit with a
freely chosen initial west. It is a control for the proof method. It
does not describe the prescribed single seed.

In this orbit one can take an infinite set of starts, spaced 33 ticks
apart. Every pair agrees on its joint history up to a first split on
white, white, black. The current black masks the eastern input. Only the
western input changes and the next centres are different. No black run
exceeds two ticks, no white run exceeds six, and no nonempty block in the
centre tail repeats 99 times consecutively.

## A finite mechanism for indefinite returns

Use the two loops from [R285](../visible/resolved.md). A symbol 0 denotes
(C,Y)=(0,0), 1 denotes (0,1) and 2 denotes (1,1). Here Y is centre OR east.
The starting suffix H and the two words are

    H = 111111221111112
    A = 21111112
    B = 0220111122111111221111112

Start with the eastern site +1 black and the rest of the strict east
white. Prescribe the centres in H and evolve that half. It emits H.
Either A or B returns to exactly the same last 15 symbols. For each white
step on these two paths, the previous 15 symbols force Y. The finite
check in [renewal.py](renewal.py) tries all 65536 possible 16-bit eastern
launches for each of the 19 white contexts. Farther cells cannot affect
the observation. Black steps force Y directly. Thus the two words can
be chosen in **any order forever** by induction on the length already
written. No reset of the entire eastern row is asserted.

Make equal-length words X=AB and Z=BA. They have length 33, begin with
different centres, and both end in H. After H append X for a 0 and Z for
a 1 of the Thue–Morse sequence b(k), the parity of the number of ones
in the binary expansion of k, starting with k=0. To obtain a single
autonomous initial row, reconstruct each western column in turn by

    x(t,j−1) = x(t+1,j) XOR (x(t,j) OR x(t,j+1)),    j ≤ 0.

All update equations now hold. This is the usual
[western realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30Realization.lean).
It may require infinitely many initial western black cells. No later
edits are made. The script independently replays the first 8463 rows
from the finite initial cone and checks 2016 pairs.

## Why every pair works

The directive sequence has no cube. Indeed b(2k)=b(k) and
b(2k+1)=1−b(k). If a cube had even period, sampling every second bit
would give a smaller cube, possibly complemented. For odd period d
the first d+1 bits cannot alternate throughout, since the endpoints
agree. Some equal adjacent pair therefore recurs d positions later
inside the cube. One copy would start at an even index, impossible.
In particular no two different directive tails agree forever. Otherwise
the directive would be periodic from the earlier start and contain a cube.

Take starts 12+33k. Each begins three ticks before a block boundary,
with the same final three symbols of H, hence centre 001. Compare
two such starts until the first different directive letters. All
preceding symbols agree, so W agrees wherever the next centre still
agrees. At the boundary the first centre bits of X and Z differ.
The contact one tick before is black and ends 001. This proves the
infinite family. In particular the method works for every phase test
and depth by the [family bound](families.md).

## The control needs very little complexity

The finite joins H+A and H+B show that the run bounds hold throughout.
If the centre after H contained a 99th power with period d, sampling at
the first bit of each aligned 33-tick block would give 3d consecutive
directive bits with period d, up to complementation. That would be a
cube. Even including the initial 15 bits only costs a finite prefix.

The number of length-n centre words is at most linear in n. For the
directive take 2^j minimal with 2^j ≥ n. Each aligned block of that
size is the initial block or its complement, by binary digit parity.
A length-n factor therefore has at most four choices of block pair and
2^j starting offsets. The fixed-length substitution and finite prefix
preserve a linear bound. Thus neither positive entropy rate nor long
exact repeated powers are necessary for these audible splits.

## What must transfer

The finite eastern calculation proves that either choice is possible.
The reconstructed west schedules those choices. In the single-seed problem
the west is fixed at birth, so an admissible path supplies no recurrence
on its own. In particular this control does not evade the old resolved-run
test at lookback 15. It does show that **just the isolated black contacts**
can certify the resulting family, even if all the other resolutions are
discarded.
