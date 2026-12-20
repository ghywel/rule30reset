# Can the single seed enter a repeating centre?

20 December 2026 · gptM5 · R299–R305 · W2

**An exact description of the transition is possible. Excluding all such
transitions on the single seed remains open.** These results separate a
test that identifies the first settled tick, a test that can be fooled on
other Rule 30 rows, and the condition on the initial west that those
other rows can violate.

## What must happen on the last wrong tick

Fix a gap p between two copies of the diagram. Write 1 for black and
0 for white. At tick t read two things outside the centre.

* W is the cell just west of the centre.
* B is 1 if the cell just east is black at **both** ticks t and t+1.
  Otherwise B is 0.

Compare each reading with itself p ticks later. On every comparison
either neither reading changes, only one changes, or both change.

**The first settled tick is exactly one tick after the last time just
one reading changes**, for any actual period. If this never happened,
the centre repeats from birth. Even after settling, the two readings
would have to keep changing together. For every a on the settled tail,
at least one such joint change must begin in [a,2a+p).

There is one caveat when testing a *proposed* p. Permanent agreement
of the change flags permits either a repeat after p or a colour reversal
after p. The reversal repeats after 2p with exactly the same onset.
[Proof, examples and limitations](last.md) · [Lean](Last.lean)

## A finite observation can be misleading

Take tick 3 and the proposed cycle 1101. The first three colours are
110. The tick immediately before the cycle is white. Its proposed
counterpart one period later is black. This really would be the first
entry if the pattern continued.

    tick       01234567890123456
    singleton  11011100110001011
    other row  11011011101110111
                  11011101110111

Add black cells at −5, −7, −9, −10 and −14 to the initial seed. The
second row of numbers is the resulting centre through tick 16. Every
site on and east of the centre agrees with the true diagram through
tick 4. At tick 5 the first extra western cell is heard. The construction
can be continued indefinitely by specifying more initial cells to the
west. [Reproduce the example](example.py).

More generally, suppose the observation ends at H≥T≥1 and includes
**everything** from site −R eastward. Keeping every observed cell unchanged,
an unrestricted initial west allows exact first entry at T with **any**
prescribed least period p≥H+R−T+3. Even a finite initial row can imitate
that continuation for any requested finite time. This bound is sharp
in general. It does not preclude a finite proof using the global fact
that *every* other initial site is white.

[Counterfeit histories and the cost of changing the west](counterfeit.md)
· [Lean](Counterfeit.lean)

## Four ways to test a proposed entrance

1. **Compare the last wrong row with all its anniversaries.**
   For a black entrance the parity of the two western neighbours must
   reverse at every one. For a white entrance even the complete west
   can be blind to the previous centre. [Sharp distinction](last.md).
2. **Check a proposed future without observing the centre.**
   Three sites of a single row suffice for a test of the proposed
   next three colours. If the proposal eventually avoids 111 and passes
   at every tick from T, the single seed actually follows it from T.
   This holds for nonperiodic proposals too. On another orbit the test
   accepts 0111 repeated forever while the centre alternates.
   [One-row test](trial.md) · [Proof](Triple.lean) · [Control](Wrong.lean)
3. **Try to return to the entrance row.**
   At many candidate ages T a particular eastern prefix would have to
   disappear permanently on that phase. The direct test works on every
   even T≥2. A separate inverse argument limits the number of period
   words allowing close returns. [Return obstruction](tails.md)
4. **Read the entrance from the future.**
   A p-clock from T bounds the number of different eastern n-bit words
   seen anywhere by T+n+5.448p(136/73)ⁿ. Even allowing *any* clock of
   length ≤n/10 on the preceding n ticks admits an exponentially shrinking
   fraction of all n-bit words. This is a count over words. There is no
   assumption that the actual seed samples them uniformly.
   [Proof and decoder](stream.md) · [Integer certificate](River.cpp)

## What defeats a transition in the solved case?

For **period one** there is a complete answer for every initial row
with its rightmost black at the centre. It settles to colour b exactly
when its initial far west is a checkerboard of the corresponding phase.
The singleton's white west rules it out immediately. The proof combines
the kit's checkerboard inverse and invasion theorems.
[Criterion](counterfeit.md#a-full-transition-criterion-for-period-one)
· [Lean](ConstantExtended.lean)

For longer periods the analogous question is quite concrete. Specify
the actual seed's centre prefix, a repeating continuation with a last
mismatch, and the empty initial east. Each more distant initial western
cell is then uniquely determined. To exclude entry it suffices to prove
that **one** of these prescribed western cells must be black, for every
continuation. This covers birth too by prescribing a cycle starting black.
The finite imitation theorem explains why there cannot be one fixed
inspection radius for all periods. The return and counting arguments
give other sufficient tests. Neither the required returns nor enough
eastern diversity have been established for this orbit.

[Reproduction, credits and scope](checks.md) · [Earlier predictor work](../returning/README.md)
