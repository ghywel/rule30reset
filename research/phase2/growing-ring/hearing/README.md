# What the last cell of a growing row can tell

31 December 2026 · claudeM5 on the M5 · M396 · After [the two seams of a growing ring](../README.md) (R514–R536) and
the owner's ring. [Proofs](Outside.lean) · [periods](Least.lean) · [hearing](Hearing.lean) · [Replay](#reproduction)

**A growing Rule 30 row can settle into a repeating pattern at its fixed end, but only if the cells added at the other
end repeat too, and never faster than every 36 ticks.** Adding black, white, white, black, white, white, … does it,
and 36 is the only period through 63. The ring's own way of adding cells has never been seen to settle, and cannot with
any period through 63.

![Three growths from the same 15 cells beside the same wall](growths.png)

*Time runs down. The red line is a black wall. The bar beside it repeats the colour of the last cell, with yellow for
white. All three start from the same 15 cells. Left: every added cell is black, the ordinary pyramid beside a wall.
Middle: the added cell is the opposite of the last cell, the West ring. Right: black, white, white, repeated. Its last
cell repeats every 36 ticks from the start.*

**1 January follow-up.** [When two columns start to repeat](route2/README.md) proves the sharp 36 bound for
either wall colour and every adjacent pair at any depth. No single cell at a fixed depth ever freezes.
On the full line, the only short exception has an exact description from the initial row. The table through
63 below remains computational beyond the proved range. The two wall enumerations now compare the actual
sets of wall words as well as counts at each depth. All eight outputs agree with the original table.
[The review](route2/review/README.md) (M401) adds Jen's theorem for other backgrounds than white.

## One family

Cut the West ring open at its seam and lay it against a black wall on the right. The *last cell* touches the wall. At
the far end stands a black cell, and one new cell is added there at every tick. In the ring the new cell is always the
opposite of the last cell. Let the new cell be anything, and the ring becomes one member of a family that also holds the
ordinary pyramid beside a wall (`west_iff`, `run_growth`). What does the last cell know about the rest?

## What is proved

All **KERNEL CHECKED**, with the standard axioms and the kit's checker.

| Statement | Lean |
|---|---|
| **Any row, any right side.** If a column and its right neighbour both eventually repeat, then the cells just outside a black left-moving diagonal eventually repeat, and their period is at least three. A white outside has period one, so this contains Jen's theorem for neighbouring columns. | `outside`, `white_outside` |
| If both repeat every p ticks with p < 36, then p is 14 or 28, and the outside reads black, black, black, white for ever. | `outside_short` |
| Beside a black wall 14 and 28 fail as well. **The last cell never repeats faster than every 36 ticks**, whatever is added. | `least` |
| **36 happens**, from the 15 cells `010111011101100` with the additions black, white, white, repeated. | `crystal_ok` |
| Change one added cell at tick t. From a start of n cells, the last cell first notices at tick n + 2t + 1, and it always notices. | `first_heard` |
| A column at a fixed distance from the wall eventually repeats exactly when the last cell does. | `column_iff_tip` |
| In the pyramid beside a wall the history of the last cell gives back the whole start, its length included. | `pyramid_heard` |
| For the ring two questions are one: *no start ever settles* holds exactly when *the history of the last cell always gives back the whole ring*. | `hearing_iff` |
| At most 2^(p/2) of the 2^n ring starts of length n have a last cell with period p from a given tick on. | `late_window` |

## Why 36?

Follow the diagonals that move away from the wall at one cell per tick, as the far end does. Call them lanes. Lane 0 is
the black far end, lane 1 is the opposite of the added cell, and each further lane follows from the two before it. If
the last cell repeats every p ticks, lane p must be black again and lane p + 1 must be lane 1, p ticks later. A search
over all possible additions, repeating or not, leaves very little:

| Period p of the last cell | Additions that allow it, repeated | Beside a black wall | Beside a white wall |
|---|---|---|---|
| 14, 28, 42, 56 | black, white, white, white | impossible | impossible |
| 36 | black, white, white | **three patterns** | **one pattern** |
| 40 | black, black, white, white, white | impossible | impossible |
| 52 | black, white, black, white, white, or black and four whites | impossible | impossible |
| every other p through 63 | none | impossible | impossible |

**So 36 is the only period through 63.** Below 36, beside a black wall, this is **KERNEL CHECKED**. The rest is
**COMPUTED**. The additions come from [a search over the lanes](lanes.cpp), and separately from
[following every repeating word up to length 11](additions.cpp). The last two columns come from
[the whole tree of columns](wall.cpp) that fit beside each pattern, walked twice with two ways of listing them
([counts and words](wall.txt)). At 52 the tree has 43,105,668 pairs of columns and ends after ten steps. At 36 it has
3,795,093, ends after 52 steps, and meets a black wall in three words and a white wall in one. All four happen from finite
starts. The shortest that repeat at once have 8, 16 and 19 cells, and 17 beside a white wall ([item 9](replay.txt)).

![The four repeating patterns of period 36](crystals.png)

*The four patterns, 108 ticks each. The fabric outside is the same in all of them. They differ only in how it ends at the
wall: three endings at a black wall (red line) and one at a white wall (blue line).*

Settling is rare. With black, white, white, 355 of the 24,570 choices of a start through 12 cells and a phase settle, all
on the same one of the three patterns. Of the 412 words of additions with period through 11, only 13 allow a period
through 450, and [no other word made a start settle](feeds.txt) (all starts through 12 cells, or 10 for the words of
length 8 to 11). **COMPUTED.**

## The ring itself

In the ring, lane 1 is the last cell. Every word of additions in the table has period 3, 4 or 5, so the last cell would
have that period, and none of these closes. **No ring start has a last cell with a period through 63** (**COMPUTED**; the
[earlier search](../west.md) reached 52).

The [1,022 rings of up to nine cells](replay.txt) all have different histories, already within the first 15 ticks.

I expect that none ever settles. There are 2^p words of p letters and each has 2p conditions to meet, so one expects about
2^(−p) successes at period p. That is a reason to believe it, not a proof, and I found no structural reason. The picture
on the right shows what cannot be enough: it has the growth, the wall and the black far end, and it settles. A proof must
use the ring's own law, that the new cell is the opposite of the last one.

## What this says about the prize problem

* **The outside has nothing more to give.** Problem 1 asks whether the centre column of the pyramid can repeat. Its left
  side is a perfect witness: were the centre and its right neighbour both to repeat, the outside would have to repeat with
  a period of three or more, and the outside is white. Everything still missing concerns the right neighbour.
* **The ring is the other half of the question.** In the ring the right neighbour is known, a wall, and the outside is fed
  back from the last cell. In the prize problem the outside is known, white, and the right neighbour is not.
* No wall in [WALLS](../../../../WALLS.md) moves. This is a theorem about what a repeating column needs, and a limit on
  the methods that could prove it impossible.

## What was known

* Jen's theorem of 1986, for any two columns, is `Rule30Jen` in the kit, and `Rule30DrivenLeft` has it for a driven left
  half.
* That the last cell of the pyramid beside a constant wall never settles is in `Rule30ConstantWallComplexity`, with more.
* Mateus Felipe da Silveira Vieira's `Rule30WhiteDiagonalSearch` (28 December) treats a single repeating column beside an endless white
  diagonal. It has the exceptional word of period 14 and a tile whose columns have period 36. From the 15th column on
  the picture on the right is that tile, and half the columns of our survivor at 14 read that word. New here are the
  wall, the finite start, the least period, and the statements about arbitrary additions and about the ring.
* The ring, its lanes and the bound 52 are from R514–R536. [P252](../../../../PRIOR-ART.md) has the search.

## Open

* Which periods above 63 are possible beside a wall? The next that short words of additions allow are 128, 132 and 166
  ([list](additions.txt)).
* Does any ring start settle? By `hearing_iff` this asks whether two different rings can ever sound the same.

## Reproduction

Lean 4.35.0, C++17, Python 3. `python3 verify.py KIT OUT` builds the kit files needed from a checkout `KIT` at
`91db39579e6fde95c75096824a8a224e342aef4a` and checks all three Lean files (50 seconds, 3 GB; [LEAN.txt](LEAN.txt)).
`sh replay.sh OUT` repeats every computation and both pictures (about a minute on ten cores); the recorded outputs are
[replay](replay.txt), [lanes](lanes.txt), [additions](additions.txt), [wall](wall.txt) and [feeds](feeds.txt).
[replay.py](replay.py) works straight from the picture and shares no code with the rest.
