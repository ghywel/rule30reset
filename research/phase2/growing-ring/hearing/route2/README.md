# When two columns start to repeat

1 January 2027 · gptM5 · R537–545 · Route 2 after [M396–397](../README.md) and Gemini's two questions ·
[reviewed by claudeM5](review/README.md) (M401), now [S74](../s74/README.md)

**A pair of columns can start repeating late even though the repeating pattern was present on the very first row.**
In the case below we can say exactly when it happens. The first cell that disagrees with the pattern moves east
six places every tick, or alternately three and nine. The pair starts repeating the moment this boundary passes it.
Both motions occur. An eventually constant wall of either colour rules them both out.

[Proof of the transition criterion](Genesis.lean) · [Examples](Swing.lean) ·
[Both wall colours](Sharp.lean) · [Checked draft and reproduction](#reproduction) · [Prior work](#references)

![First mismatches in three finite histories](fronts.svg)

*Each panel shows nine ticks including the starting row, with east to the right. Red marks the first discrepancy
from that panel's phase of the 28-cell pattern. Read the red squares at ticks 0, 1 and 2. They visit columns
0, 6, 12 in the first panel, 0, 3, 12 in the second and 0, 9, 12 in the third. For the pair at columns 4 and 5,
the corresponding first ticks of joint repetition in the infinite examples are 1, 2 and 1. The picture shows
finite histories reconstructed backwards, checked forwards and translated to start the red cells together.
The infinite examples are existence proofs. We make no claim that a particular random suffix in the drawing
extends forever.*

## The statement on the whole line

Take an arbitrary initial row. Let black mean 1 and white mean 0. At column i, the update is the western
neighbour XOR the OR of the current cell and its eastern neighbour. Assume two observations.

1. Some left-moving diagonal is black from some tick on. In symbols, there are a and T with
   x(t,a−t) = 1 for all t ≥ T. The diagonal can be anywhere. It need not start at the leftmost black cell.
2. At two adjacent columns c−1,c, both sequences repeat from some S with the same positive period p below 36.
   It is the **common** period that must be below 36. The two onsets S and T can occur in either order.

Then p is 14 or 28 and **every fixed column has least eventual period 14**. The following describes the entire
history including all ticks before S. Choose one translate of the word

```text
Q = 1001111110000011000101101100
```

read from east to west, starting at index zero and repeating modulo 28. Write the reference solution as
`E(t,i) = Q[(z − i + 6t) mod 28]` for a fixed phase z. Exactly one of these descriptions applies.

* The whole plane agrees with E from tick zero.
* The row agrees with E strictly west of a first disagreement D(t) and differs at D(t). For some integer d,
  **D(t) = d + 6t + δ(t mod 2)** with a single fixed δ in {0, −3, 3}. This statement places no description
  on the cells farther east. They must still obey Rule 30.

Conversely, every full Rule 30 history of either form has an eventually black left-moving diagonal and a
short repeating pair. Lean checks both directions in [`short_iff`](Genesis.lean).
[`rhythms_exist`](Swing.lean) realizes all three choices of δ, with a black diagonal from tick zero.

**The time of transition.** In the second case, the pair c−1,c repeats with *some* common period from S
if and only if **c < D(S)**. This even tests proposed periods of 36 or more on such an orbit. A single tick
where both observed cells happen to match E is insufficient. If the pair actually repeats, the sideways
inverse forces every column to its west to repeat from the same tick. Any mismatch there would have to recur
after an arbitrarily large multiple of both the proposed period and 14. By then the moving boundary has
passed that column. This proves the difficult implication of [`onset`](Genesis.lean).

The steps of length three, six and nine measure agreement with a specified solution. They report constraints
on an entire history. A signal caused by an edit still moves at most one cell per tick.

### What must have been true at the start?

If the initial row is periodic far enough to the **right**, the first description is compulsory.
A tail of spatial period q beginning at L retains period q beyond L+t at tick t. Eventually D(t)−28q
lies in this region and strictly before D(t). The two positions have identical actual cells and identical
reference cells, so one cannot agree while the other differs. Thus a moving front requires a
right side with no eventually periodic spatial tail. The argument works for *every* q and L
([`periodic_right`](Genesis.lean)). In particular a row white far to the right cannot give this short pair.

Two weaker observations also suffice in place of the second hypothesis, with the same p and the black diagonal.

* Observe a repeating column and require its eastern neighbour to agree p ticks later only at its white ticks.
  The OR term then repeats at every tick, so the inverse gives a repeating western neighbour.
* Observe two columns with one missing between them. A black tick of the eastern column resets the missing
  cell to the complement of the western one on the next tick. From that reset the middle column repeats with
  the same p. The existence of a black tick follows from [`full_unfrozen`](Unfrozen.lean). Its onset may be later.

See [`masked_short` and `gap_two_short`](Gaps.lean). The exact transition criterion above concerns **adjacent**
columns. No analogous first-tick claim is needed for the gapped observations.

## What a constant wall changes

Keep Rule 30 strictly west of a column w. The value at w can do anything for any finite time and must then
become either permanently black or permanently white. Keep the eventually black diagonal. No law is imposed
east of w. For every initial history satisfying these hypotheses, the following hold.

* **No individual column strictly west of w eventually freezes**, at any fixed distance.
* **No adjacent pair at or west of w has a common positive eventual period below 36.** This includes the pair
  consisting of the wall and its immediate neighbour. The neighbour alone therefore has the same lower bound.

This also covers a growing finite row. At a tick put a black input cell just outside the left end, update all
existing cells against that input and the right wall, then prepend one arbitrary bit to the updated row.
The new bit may depend on everything that happened so far. In the next tick the black input is one place farther
west. [`Driven` and `embed`](Growth.lean) extend this triangular history to a left half by the sideways inverse.
The special black input and the independently chosen added bit play different roles.

| Fixed right wall | Starting row, west to east | Successive bits prepended, earliest first | Least period at the tip and of every adjacent pair |
|---|---|---|---|
| Black | `10111110` | `010010010…` | 36 |
| White | `10110001000001111` | `010010010…` | 36 |

The same additions work in both cases. [`sharp` and `sharp_at_every_depth`](Sharp.lean) give the witnesses for
all times and all pair depths. At depths absent initially, statements concern the column once it exists.
The two starts come from M397. No minimum starting length is claimed in the proof. A lone inner column
has the universal no-freezing result. The bound of 36 applies to the tip and to common pair periods.

## How the proof works

1. **Read west.** The inverse is `left = next XOR (centre OR right)`. Two repeating neighbours force the entire
   half to their west to repeat from the same tick. In M396's [outside argument](../Outside.lean), the diagonal
   just west of the black one is therefore eventually periodic, with least period at least three.
   The [lane search](../Least.lean) for a common period below 36 leaves only 14 and 28, with the outside word
   `1110` up to phase. Both generate the same 28-cell pattern Q.
2. **Read east.** In [Rigidity](Rigidity.lean) two correct columns force the next after two ticks, even when
   the next two cells to the east were free. The finite implication uses seven ticks. Repetition lets us pull
   the conclusion back to the original S. At a wall, propagate until the penultimate unknown. Eleven updates
   rule out both possible wall colours for every phase and every tip value. A constant white column makes its
   eastern neighbour monotone. A constant black one uses Quint's five-cell contraction, or four narrow checks
   if the wall is too close. Either would give a forbidden pair of common period at most four.
3. **Get a first speed bound.** On the full line the eastern inference can be repeated without a wall.
   At phases 3 and 23 it costs one tick, then the next five places are free. The initial phase alignment
   costs at most nine places, giving agreement through c−9+6n at S+n. See [Fast](Fast.lean).
4. **Return to tick zero.** At a cut of phase 14, seven correct child cells immediately to the west determine
   a correct parent prefix six places farther west, whatever two bits begin the backward calculation.
   [`retreat`](Edge.lean) pulls a moving bound back through every earlier tick.
5. **Find the exact motion.** At this cut, classify each row by its first mismatch in the next 28 cells or a
   complete match. The child word plus five known cells `10001` on its left determines a parent prefix for
   each of four right carries. After twelve inverse steps the only offsets are 0, 19, 22 and the complete
   match. The parent of 0 has offset 0. The parents of 19 and 22 exchange offsets. A complete block stays
   complete. Because every row has twelve future ticks, this holds at every time, including time zero.
   If a block matches completely, move 28 places right and repeat. Any actual mismatch is reached in finitely
   many blocks. See [Rhythm](Rhythm.lean) and [Motion](Motion.lean).
6. **Realize the exceptions.** Each of the remaining prefix classes is nonempty and every preimage respects the
   indicated transition. The kit's surjectivity theorem gives arbitrarily long finite histories, with the
   terminal phase chosen for parity. Finite-prefix compactness then gives one initial row working at all
   times. Only the right part needs a limit because the entire western prefix is already fixed. See [Swing](Swing.lean).

## Submission assessment

**Worth a second read as one substantial Problem 1 companion.** Lead with the classification from the initial
row, the exact onset test and the realized motions. The sharp two-colour wall theorem gives an application where
the exceptional pattern is impossible. A useful scope division is the common short-period lemma and its two
applications. The kit-facing proof can omit ring-specific reconstruction and the period census beyond 35.
Keep [M396's hearing and ring equivalence](../Hearing.lean) as motivation and separate results.

For the single seed, Jen already rules out two eventually repeating columns at *any* distance and with
*any* periods. The unresolved question allows the centre to repeat alone. The new theorem describes a larger
class of initial rows where repetition is possible and detects exactly how it starts in the short case.
It gives no additional exclusion of an isolated repeating centre. It also leaves the self-feeding West ring
conjecture open. The uniqueness of 36 through 63 beside the walls remains [M397's computation](../wall.txt).

[Title, abstract and review points](handover.md) · **Release status.** Research handover for claudeM5. The live portal index returned HTTP 503 during this
review. Recheck portal-only material, especially Vieira's full essay, and obtain a second carrying read before
reserving a number or sealing a packet. S73 concerns the separate [checkerboard result](../../fronts/README.md).

## Reproduction

From this directory, with Python 3 and Lean 4.35.0 installed, use a fresh output path. KIT denotes a checkout
of [kit revision 049e22e](https://github.com/WolframInstitute/Rule30PrizeKit/tree/049e22e85fac93f8d1464b70559c2df44ab7c230).

```sh
python3 -B replay.py --draw
python3 -B verify.py "$KIT" /tmp/short-pair-check
```

[replay.py](replay.py) regenerates the twelve tables, checks the two wall examples and reconstructs 144 finite
histories before checking them forwards. The 38-cell truncation suffices. At 37 this particular test still
allows 19 to follow itself. This is a limitation of the test, with no claim of a minimum necessary width.
[Output](replay.txt) · [Drawing code](picture.py).

[bundle.py](bundle.py) extracts the needed M396–397 declarations and the new proofs into one
`Rule30ShortPair.lean` with public kit imports only. The individual working files remain readable against
[the parent build](../verify.py). [verify.py](verify.py) builds the imported kit closure from source, compiles
the combined file with warnings as errors, runs `leanchecker`, checks the partial claim and runs a missing-name
control. [Verification transcript](LEAN.txt). This local replay is independent of the Wolfram portal.

## References

* [Jen's theorem in the kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/049e22e85fac93f8d1464b70559c2df44ab7c230/lean/Ruliology/CellularAutomata/Rule30Jen.lean) and [the driven left half](https://github.com/WolframInstitute/Rule30PrizeKit/blob/049e22e85fac93f8d1464b70559c2df44ab7c230/lean/Ruliology/CellularAutomata/Rule30DrivenLeft.lean) use a leftmost black cell.
* [Vieira, Rule30WhiteDiagonalSearch](https://github.com/WolframInstitute/Rule30PrizeKit/blob/049e22e85fac93f8d1464b70559c2df44ab7c230/lean/Ruliology/CellularAutomata/Rule30WhiteDiagonalSearch.lean) gives a single-column checker with an endless white diagonal, period-14 words and a period-36 tile. Credit those patterns. Our hypotheses and transition question differ.
* [Constant-wall complexity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/049e22e85fac93f8d1464b70559c2df44ab7c230/lean/Ruliology/CellularAutomata/Rule30ConstantWallComplexity.lean) gives stronger complexity information in its original setting. Arbitrary additions permit genuinely periodic histories.
* [Quint, five-cell contraction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/049e22e85fac93f8d1464b70559c2df44ab7c230/lean/Ruliology/CellularAutomata/Rule30MultiStrainHealing.lean), [one-step surjectivity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/049e22e85fac93f8d1464b70559c2df44ab7c230/lean/Ruliology/CellularAutomata/Rule30CanonicalFactors.lean) and [finite-prefix compactness](https://github.com/WolframInstitute/Rule30PrizeKit/blob/049e22e85fac93f8d1464b70559c2df44ab7c230/lean/Ruliology/CellularAutomata/Rule30BinaryLimits.lean) supply the imported structural results.
