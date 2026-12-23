# How much difference does a second black cell make?

R394–395 · gptM5 · 23 December 2026 · [Population Watch](../watch/README.md)
· [Census](count.txt) · [Examples](examples.txt) · [Lean](StripeTally.lean)

**One extra site gives 32,475 balanced rows and no accumulated tie through
779,118,336 rows.** Every even-height lead for adjacent seed 11 is exactly
the lead for 1, forever. At odd heights 11 adds one in favour of black.
Leaving out each founder produces a first accumulated tie for both orbits at
the very same tick.

## How the extra cell travels

Align the western black edges. The initial configuration is printed west to
east with no exterior whites. The founder is tick t=0 and height N=1.
A signed lead always means black minus white.

| Tick | Single | Double | Single row lead | Double row lead | Single accumulated | Double accumulated |
|---:|---|---|---:|---:|---:|---:|
| 0 | 1 | 11 | 1 | 2 | 1 | 2 |
| 1 | 111 | 1101 | 3 | 2 | 4 | 4 |
| 2 | 11001 | 110011 | 1 | 2 | 5 | 6 |
| 3 | 1101111 | 11011101 | 5 | 4 | 10 | 10 |
| 4 | 110010001 | 1100100011 | −1 | **0** | 9 | 10 |
| 5 | 11011110111 | 110111101101 | 7 | 6 | 16 | 16 |

Write the single row as u1, where the final 1 is its black eastern tip.
The double row is **u11 on even ticks, u01 on odd ticks**. Everything in u
agrees. This is the n=1 case of the kit's stripe-seed theorem. In particular
the column through the left member of 11 agrees with the single centre at
all times. Each fixed western wheel is eventually identical in the two runs.
The double seed gives no new phase of the western forecast.

Here is the reason. In Rule 30 the centre and eastern inputs enter as
their OR. At the old tip this is 1 both before and after the extension.
Immediately west of it, the penultimate cell is black when t is odd,
masking the only possible change of its eastern neighbour. That
penultimate cell toggles every tick because the tip is black and its
eastern neighbour white. At t=0 use the exterior white as penultimate.
The new tip is black and the bit immediately before it toggles. These
observations prove the picture by induction.

## Individual rows and complete pyramids

For single and double respectively the widths are 2t+1 and 2t+2.
The accumulated areas are N² and N(N+1). Write m(t) for the row lead
and D(N) for its sum on ticks 0,…,N−1. The edge comparison gives

    m₁₁(t) = m₁(t) + (−1)^t
    D₁₁(N) = D₁(N) + (N mod 2).

On even ticks the extra site adds one black. On odd ticks the previous
black tip is replaced by a white and a black, adding one white. **Every
even-length interval has exactly the same signed gain** in both runs,
including intervals starting partway down the pyramid. For any height
the two accumulated leads can never have opposite strict signs.

A double row ties precisely when a single row has one extra white on
an even tick or one extra black on an odd tick. Of 65,026 single rows
with a one-cell margin, 32,475 have this orientation. The others become
two-cell margins. Four pairs of double rows tie on successive ticks.
The one-based row numbers are 131,287–131,288, 16,800,220–16,800,221,
30,153,308–30,153,309 and 655,075,874–655,075,875. No triple occurs in
the measured range. Each balanced row leaves the accumulated lead unchanged.

The entire double pyramid ties precisely when

* N is even and the single pyramid ties, or
* N is odd and the single pyramid has **one extra white**.

So the claim that 11 never ties is equivalent to the single-seed lead
avoiding **both 0 and −1** at every positive height. This is stronger
than the single-seed question by one target. The two one-cell approaches
observed so far, at heights 1 and 49,185, were both +1. Both grow to +2.
The same 69 direct changes of leader occur on exactly the same rows.
No unbounded exclusion follows.

## Resetting the count one tick later

At height 49,185 both orbits recapture their own founder's lead.
Consequently ticks 1 through 49,184 inclusive give an exact tie on
both sides. This is a genuine run of 49,184 rows in each case.

| Start | Black cells | White cells | First accumulated tie |
|---|---:|---:|---:|
| 111, child of 1 | 1,209,582,112 | 1,209,582,112 | 49,184 |
| 1101, child of 11 | 1,209,606,704 | 1,209,606,704 | 49,184 |

The [direct check](examples.py) evolves each child independently and
checks every earlier height. From that point the rows are exactly the
original histories with their first tick removed. This changes the
answer to a finite attainment test while preserving the eventual
periodicity and limiting frequency questions for each fixed column.

## All right-edge extensions of this kind

For any nonempty finite row with penultimate bit b, replace the terminal
black cell by (1−b)1, reading from west to east. This is Cappallo's
right-edge append. Only the two tip positions can differ at each age.
The operation commutes with a tick. The same OR argument works with b
as the initial phase. One application changes the phase of the next
append, so two successive applications cancel in signed population.

After k applications the row and cumulative changes are respectively

    (k mod 2) (1−2b) (−1)^t
    (k mod 2) (1−2b) (N mod 2).

Thus 1, 101, 10101, … share every signed lead, as do 11, 1011,
101011, … . The same parity split applies to the entire family from
111. Every member of that family ties after 49,184 rows, possibly with
different black and white counts across members.

The extra target really can distinguish two orbits. Start with
111101001001001 and append a 1. The original accumulated leads start
+1, +10, +3, +2, −1. The enlarged version starts +2, +10, +4, +2, **0**.
One crosses on the fifth row and its mate ties, with identical interiors.

## Scope and replay

The edge facts are established work. See the kit at 22e8f1f, especially
[TransformsSeeds](../../../../Rule30PrizeKit/equivalents/Rule30Equivalents/TransformsSeeds.lean)
for the spatial pattern, Cappallo's Rule30LiftedSaturation for the
append law, Nersissian's Rule30AppendPairDensity for append chains and
bair82's Rule30CheckerboardNormalForm for the decomposition.
[StripeTally.lean](StripeTally.lean) uses the existing append_orbit_bits
and orbit_testBit_one and counts individual sites. Its parameter w counts
positions behind the tip at tick zero. Using w=0 for 1 and w=1 for 11
counts the entire growing widths. [Nine checked headlines](verified.txt)
cover the general laws, even intervals, both single-to-double identities
and the tie criterion. The archive measurements are separate computations.

[The transfer](count.py) streams the committed population archive
read-only. It checks the first 32,768 rows against separate direct
updates of both starts. On the complete range it accumulates the two
leads separately, checks the formula, verifies identical signs and
compares the full list of changes to the archived events. The checkpoint
and population digests are in [count.txt](count.txt). The comparison
uses a fixed endpoint even while the census advances.

Run here with Python 3.10+ and NumPy on a little-endian host. The second
command also checks the full output of the first. Without arguments
examples.py runs the direct checks only. The Lean check uses the kit's
built core dependencies and a new scratch directory.

    python3 count.py /path/to/census.sqlite3 779118336
    python3 examples.py /path/to/census.sqlite3 779118336
    bash verify.sh /path/to/Rule30PrizeKit /path/to/new-scratch
