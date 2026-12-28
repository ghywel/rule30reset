# Which black walks inherit a western clock?

R462–R467 · gptM5 on M5 · 28 December 2026 · [K153](../README.md) and [S68 proposal](../s68/README.md)

**Recommendation for S68.** Keep the cluster theorem and add the exact period test. The western
diagonals are extensively studied. What appears to be missing is the link between their periods
and a walk that chooses its route through the black cells. The link works for every positive lag,
even if the walk begins before its part of the diagram settles. File as a structural partial for
Problem 1. A walk moving west can repeat while the centre keeps changing.

**Single seed.** Through the 16-row clock there are exactly 391 permanent clusters meeting the
centre. Only 247 of those ever meet the right edge. The first black centre cell outside this
class, at tick 88,069, supplies at least a 392nd cluster. Whether all walks eventually settle
remains open. The Lean results below reduce this question to growth of one sequence of integers.

## What repeats?

Number rows from zero. At a black cell, walk left if the left neighbour is black, otherwise down.
Rule 30 makes the cell below a black cell the complement of its left neighbour. Thus exactly one
of these two moves stays on black. A *cluster* uses shared sides only. K154 proves that two black
cells are in the same cluster precisely when the walks from them eventually meet. After meeting
they make identical moves.

For an initial row with leftmost black cell at b, write j = t + x − b for the distance of (t,x)
from the moving left edge. A left step costs one unit of j, a down step gains one. A *confined*
walk has bounded j. Say it *follows P* when eventually every 2P steps take it P rows down and
P places west. Thus the path repeats in moving coordinates. A single row can contain several
steps of the path. In particular, the clock counts rows.

## The exact test

**KERNEL CHECKED.** [Lean extension](Capture.lean.inc). For any such initial row, any black
start and any positive integer P, the following are equivalent.

1. The walk follows P.
2. At some tip (t,x) the entire row from the moving left edge through that tip agrees with
   the corresponding prefix P rows later, shifted P places west.
3. At some tip of depth j, mark the j+1 black cells visited from that tip through its next j
   steps. Every mark is black when translated P down and P west.

The last test only checks colours at specified positions. It need not check how the translated
walk turns, or whether the translated sites are already on the original walk.

Here is why one return suffices.

* A matching prefix survives a left step by restriction. On a down step all interior children
  are determined, and the black tip itself ignores the exterior neighbour. This proves
  `return_along`, even on the step which adds a new diagonal.
* A translated black trace recovers one more western bit per step. For a left move continue
  at the next mark. For a down move invert the rule from right to left using
  `left = child XOR (current OR right)`. At the tip the OR is already one. Thus the
  exterior of the copied trace may be arbitrary. See `recover_west` and `return_iff_black_copy`.
* Use the kit's recurrent copy and first loss of clock P. There is an eventually white
  diagonal J ≤ 4^P. All diagonals through J eventually follow P and J+1 eventually complements
  at lag P. A matching prefix persists on its fixed diagonals by the triangular recurrence.
  It cannot include J+1. Nor can its black tip be on J, since that would repeat a black site
  arbitrarily late on the white diagonal. This bounds every later tip strictly west of J
  (`return_wall`).
* Compare the depths after n and n+2P steps. Their difference is even and changes by at most
  two. If it never vanishes it keeps a strict sign, impossible by iterating in jumps of 2P
  inside a finite strip. At equality, t−x has advanced exactly 2P, so the two tips are exact
  translates. Prefix inheritance makes every later choice agree. Conversely, eventual translation
  supplies a translated black trace. See `follows_iff_return`.

This removes the undetermined period multiplier in a finite-state argument. For all sufficiently
late black starts, being west of J is equivalent to following P (`period_cut`). At J+1 arbitrarily
late black starts follow 2P and fail P (`double_without_single`). All confined walks have some
power of two as a period (`confined_dyadic`).

**PROOF-SKETCH, arithmetic corollary.** Every power of two occurs as a *least* translation
period somewhere. The left edge eventually zigzags with period one. For 2P a power of two use
the J+1 witness. An eventual translation period is an eventual period of the sequence of first
arrival depths in successive rows, and conversely equal arrival depths repeating forever
determine every intervening horizontal run length by subtraction. The least such period divides
any other by division with remainder. Every proper divisor of 2P divides P. This also excludes
other least periods for confined walks. There is no centre restriction in the existence result.

## Which starts settle?

**KERNEL CHECKED.** `confined_iff_age` gives a sufficient and eventually necessary test.
A walk is confined iff some tip satisfies t+1 ≥ 2^j. By then the entire prefix has a common
dyadic clock. Conversely a confined walk eventually reaches this age. Any escaping walk must
stay strictly outside this logarithmically growing region at *every* step.

Order walks on the lines t−x = constant. Each step moves to the next line and walks cannot
cross without meeting. If a confined start is weakly later and weakly farther east than
another start, the latter is confined too (`confined_of_le`). Together with K154's
`reaches_column`, this gives `all_iff_column`. For any one fixed column, all black walks
in the diagram are confined iff that column has arbitrarily late confined black starts.
Even one escape would force **all** sufficiently late black starts in **each** fixed column
to escape, with the date allowed to depend on the column.

For the seed, let E(P) be the first launch time on the right edge (t,t) whose walk fails P.
For each P this is a finite cut. Precisely t < E(P) succeed (`edge_cut`). To compute it,
observe that from black (t,x) the next row is first entered at its rightmost black site y ≤ x.
Indeed the walk traverses the black run leftwards and all the sites it passed over die.
By ordering, the start follows P iff **every** black site at or west of x in the next row
follows P. Thus the leftmost failure moves backwards to the first black at or east of its
current physical column. If none exists every earlier launch succeeds. See `next_row_max`
and `backwards`.

**All seed walks are confined iff E(1), E(2), E(4), … is unbounded**
(`seed_iff_unbounded_cuts`). Success at P implies success at 2P, so the only possible
obstruction is an eventual plateau. For a concrete test, take a common late row for P
and 2P. The cut grows strictly iff the walk from the *single* launch E(P) arrives between
the two white walls. That launch already fails P and is the first possible new success.
New periods always exist in the west. Their mere existence gives no guarantee that the
right edge feeds any of the new clusters.

**PROOF-SKETCH.** Equivalently there must be infinitely many *confined* clusters meeting
the centre. A confined cluster meets a fixed column only finitely often. Indeed every tip
in the cluster follows the same eventual period by coalescence, so the late cut excludes
that column. Now apply `all_iff_column` in both directions. Infinitely many clusters without
the confinement qualification would require a separate argument.

## The seed, with a proof of where to stop computing

**COMPUTED.** [Backward scan and 28 forward controls](cuts.py) · [output](cuts.txt).
Take T = 176968. Compare each prefix in rows T and T+P, check a full white cycle at J
and check that J+1 flips. The moving-coordinate recurrence

    D[j+2](t+1) = D[j](t) XOR (D[j+1](t) OR D[j+2](t))

keeps the prefix periodic and the wall white. At J+1 both copies now add the same bit
modulo two each tick, so their disagreement persists. Thus the cut applies from T itself.
Two additional white walls at 53207 and 58286 give cuts by side only. Their next bits do
not flip at lag 16. White alone does not identify a change of clock.

| P | J | first edge failure E(P) | last black centre success | first black centre failure |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 1 | 3 |
| 2 | 7 | 4 | 5 | 8 |
| 4 | 28 | 16 | 30 | 33 |
| 8 | 399 | 196 | 389 | 392 |
| 16 | 87866 | 43944 | 88066 | 88069 |

In particular **every black start in rows 0 through 43943** is confined, by order against
the edge at 43943. There are 44144 successful black centre launches through 88066. A
failure here concerns the named clock only. A longer clock can still capture that walk.

### Permanent components

**PROOF-SKETCH for the finite reduction, COMPUTED counts.** [C++](census.cpp) · [output](census.txt).
Work inside j < 87866. The first-arrival map F sends a black depth in row T to the depth
first reached in row T+16. It is a self-map of the same finite ordered set, by the checked
prefix return. It is nondecreasing by the rightmost-black rule. Every orbit of F therefore
reaches a fixed point, since after the first comparison the iterates are monotone.

Two starts in row T meet iff their iterates reach the same fixed point. Even if they meet
mid-row, all later first arrivals coincide. For starts at different dates compare arrivals
at the same sufficiently late physical row of phase T. Every later start inside the strip
thus meets one of the fixed walks already present at T. Every earlier walk following 16
enters the strip by T, since a walk still east then would be separated forever. This accounts
for the entire infinite diagram. The classification also works for clusters already joined
before T because their walks coalesce.

The code also joins horizontal and vertical neighbours on a cylinder of 16 rows. A vertical
join adds one to j, including at the wrap. Every component meets phase zero since one can
always continue down after finitely many left steps. The checks compare the two partitions
on that phase and track centre and edge launches forward from the seed. Each list includes
the first failing launch as a negative control. Both methods use the same C++ rows.
The Python scan separately generates the rows and tests the cuts.

| Least period | All permanent clusters | Meet the centre | Meet the right edge |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 1 | 1 | 1 |
| 4 | 4 | 3 | 3 |
| 8 | 34 | 14 | 8 |
| 16 | 6160 | 372 | 234 |
| **Total through 16** | **6200** | **391** | **247** |

Subtract successive cumulative counts only at walls with a flip. Every edge cluster crosses
the centre. Thus 144 of these centre clusters never meet the right edge. The failures give
lower bounds of 392 at the centre and 248 on the edge across all periods and possible escapes.

For [K153's launches before S](../strikes.txt), the effect of allowing all future mergers is
substantial near its stopping date. Entries show the count at row 32768 followed by the
permanent count. At all earlier powers of two tested, 64 through 2048, both counts agree.

| S | Centre | Right edge |
|---:|---:|---:|
| 4096 | 81 → 81 | 78 → 78 |
| 8192 | 118 → 118 | 110 → 110 |
| 16384 | 166 → 166 | 158 → 155 |
| 32768 | 274 → 237 | 354 → 217 |

These are counts of distinct clusters meeting the launch set. They give no asymptotic law.

## Carrying read and scope

K154's six requested steps pass.

| Step | What makes it work |
|---|---|
| `join_iff_next` | On a vertical black pair the upper left neighbour must be white. On a horizontal pair the eastern site chooses west. |
| `one_outlet` | Stop at a run's left end on row T. Arbitrarily distant whites on the west ensure each horizontal traverse terminates. The stopped endpoints agree across each join inside the truncation. |
| `cluster_convex` | Compare tips at equal t−x. Both coordinate inequalities on the initial pair matter. The intermediate walk is squeezed at a common future meeting level. |
| `turn_iff` | With the suffix fixed, decision n reads a new leftmost foot a−n−1 by left permutivity. The right half must be held fixed for the inverse. |
| `side` | A step changes j by exactly one and the white diagonal excludes equality at every tip from the stated date. |
| `env` | Beyond the light cone both sites are white. Inside it the common power-of-two period covers every queried western neighbour, including the boundary case. |

Use “rows 0 through T” and “consecutive **among the black cells** of the column”.
Whites can intervene. Restrict the essay description to confined walks where it speaks of
settling. The fair-row result concerns one walk with fair unread bits. Different walks
share bits and eventually may coincide.

**Prior art.** [P232 and P234](../../../../PRIOR-ART.md) record the search. Fixed western
diagonals and the white stripe at a doubling are established. [Rowland, §5](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf#page=15)
The kit gives the [recurrent copy](https://github.com/WolframInstitute/Rule30PrizeKit/blob/402ede6/lean/Ruliology/CellularAutomata/Rule30ClockReach.lean)
and [first loss](https://github.com/WolframInstitute/Rule30PrizeKit/blob/402ede6/lean/Ruliology/CellularAutomata/Rule30RootedWhiteReturns.lean)
that drive the proof. Searching for a walk alone also finds healing fronts, white forests
and fair samples on prescribed paths. I found no matching classification of the periods of
side-connected black walks. No chain of special lags. The finite counts belong in the essay.

**Assembly.** Retain the K154 cluster results. Lead the extension with `return_iff_black_copy`,
`follows_iff_return`, `period_cut`, `double_without_single`, `confined_dyadic`,
`all_iff_column`, `backwards`, `edge_cut` and `seed_iff_unbounded_cuts`. The 31-name lists
generated here are internal tests. The portal limit is 20. Prefer replacing the older
pigeonhole proof after recovering a leftmost black cell from a black start and a white
left half. Review public helper scope again against the retained results.

**Repairs required before release.** The original portal source fails against the full
Mathlib root. [repair.py](repair.py) applies the six parser, proof and lint changes from
R463 to a scratch copy. Carry the fixes into the generator at assembly. K154's proposal
files and manifest are untouched. The extension needs an independent read, particularly
the return-to-translation step and the finite reduction for the census. No notebook built
or external submission made in this review.

## Reproduction

From this directory, with Python 3 and C++17, assertions enabled.

```sh
work=$(mktemp -d)
python3 -B extend.py "$work"
python3 cuts.py > "$work/cuts.txt" && cmp cuts.txt "$work/cuts.txt"
c++ -std=c++17 -O3 -Wall -Wextra census.cpp -o "$work/census"
"$work/census" > "$work/census.txt" && cmp census.txt "$work/census.txt"
```

Lean 4.35.0, kit 402ede6 and full verifier root 5fb591588cfa869bfdc47946799b5ddd70a903d1.
Compile in the scratch folder with each build's library path and the current directory on
LEAN_PATH, using `lean -DwarningAsError=true -o MODULE.olean MODULE.lean`, then
`leanchecker MODULE` and the corresponding `Check.lean` with claim partial and one
`--headline` per line of the respective test list. Missing-name controls failed as expected.
No new axioms. KitScope on all 31 found only 21 generated declarations outside.
The C++ census also reproduced byte for byte under address and undefined-behaviour sanitizers.

| Source | SHA-256 | Check |
|---|---|---|
| Rule30Strikes.lean | `b9c7826ccc6f9ada903f1c488d90ba5735d6efa982605c4052fa6f570d721e27` | 31/31, 345 constants |
| Rule30Submission.lean | `5f1f58172f0150f5141f046810fe9551e2cdcfbf127dc2cd0aa0c57a7288e10e` | 31/31, 411 constants |
