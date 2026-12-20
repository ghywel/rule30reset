# Can the previous row alone reveal the last wrong centre?

Here every observation is made at **one time** on sites −2,−1,+1.
Call their colours L,W,E. The [two-time test](last.md) has different
inputs and no restriction on the trial pattern.

## Two one-bit readings

Compute two bits of the current row before looking at the next centre.

    P₀ = W if E=0, otherwise L
    P₁ = W if E=0, otherwise NOT L

If the next two centre colours are u and v, then the present centre is

    C = u XOR Pᵥ.

For E=0 this is Rule 30 directly. For E=1, u=NOT W and the next east is
NOT C. Substitution in the second update gives v=L XOR C XOR u.
Hence the selection formula. At the last pre-clock tick s the selected
Pᵥ must have the opposite value on **every** further visit to that phase.
A return of the pair (P₀,P₁) is already sufficient to defeat that entry,
even if v is unknown.

The four possible labels of this pair are optimal for this recovery
task over unrestricted rows. Even an encoder given the entire row except
the centre cannot manage with three labels. For each distinct ordered
pair of two-bit futures, some exterior realizes the first if the old
centre is white and the second if it is black. So the four sets of labels
that decode to white, one per future, must be pairwise incomparable
by inclusion. A three-element ground set has no such family of size four.
[EntryStreams.lean](EntryStreams.lean) verifies the table and obstruction.

On the actual seed both values of P₀ occur in every [s,2s+1] for s≥4.
The proof uses the kit's centre run bounds, the fact that three zeros
force the first centre to hold, and the impossibility of six ones.
Five ones can occur. This gives no prescribed phase.
[EntryZero.lean](EntryZero.lean)

The pair itself cannot be eventually periodic. Its XOR is E. A black
E at t gives C(t)=NOT E(t+1), which starts a backward calculation.
At a white E use C(t)=W(t) XOR C(t+1) with W=P₀. Since E is black
arbitrarily late, any period of the pair gives a common period of C
and E, contrary to Jen. Under a centre clock at least one **white**
phase has one selected reading constant and the other reading not even
eventually periodic on that very phase. [EntryRecovery.lean](EntryRecovery.lean)

## Put a proposed centre A through the test

On each row t from T check just this equation, with no actual centre input.

    P_{A(t+2)}(t) = A(t) XOR A(t+1).

**Theorem on the single seed.** If A eventually avoids three consecutive
black ticks, it passes every check starting at T exactly when C=A from T.
The bound on triples may start later than T. A need not be periodic.
This is a recognition theorem. It does not say that any particular A fails.

Here is why a wrong answer cannot keep passing in that case.
[EntryResidual.lean](EntryResidual.lean) and [Triple.lean](Triple.lean)
formalize the argument.

Let d(t)=C(t) XOR A(t). Since the readings differ precisely at a black E,
a pass is equivalent to

    d(t) = d(t+1) XOR (E(t) AND d(t+2)).

After one wrong tick, two adjacent correct ticks would propagate backwards
and undo that error. Thus errors continue arbitrarily late. Choose a wrong
tick s far enough along that A has no more black triples. The following implications hold from that point.

1. When E is white the next two errors starting there are both 1. They
   are equal by the recurrence and cannot both be zero.
2. At every eastern fall ending a run at j, the errors at j+1 and j+2
   are 1. Going backwards gives d(j)=0 and d(j−1)=1, with E(j−1)=1
   (take j−1≥s). Thus C(j−1),C(j)=01 and A(j−1),A(j)=11.
   There is no isolated black at E after a white. A third black E just
   before this pair would force a third black A, by the same recurrence.
   Since E cannot stay black forever, after a fall the black runs all
   have length exactly two.
3. The first white E after each fall has A=0, hence C=1. Likewise the
   last white E before each black pair has A=0 and C=1. If two whites
   follow the fall, the first update forces site +2 black. It stays
   black while E remains white, since it updates by OR. A rise at E
   would then require C=0 on its last white, impossible. Since E cannot
   stay white forever, there is just one white.
4. The two columns would now repeat 110 at E and 011 at C in the same
   three-tick blocks, contradicting Jen for the singleton.

In particular an incorrect trial that keeps passing must have black
triples arbitrarily late. This gives a precise limit on the ambiguity
of the one-row measurements.

## Why not remove the condition immediately?

The [width-eight search](false_paths.py) allowed an unrestricted outer
neighbour and followed the possible nonzero error pairs. For lengths
through seven, the only primitive trials retaining branching in a recurrent
component, up to rotation, were 1, 0111, 01111, 011111, 0110111 and
0111111. The [output](trials.txt) concerns wrong trials, not exclusions
of centre periods. A branch in a strip need not extend to a full orbit.

There is also an exact full-line example. Repeat each of these rows in
space with site zero in the first position, and repeat the four rows in time.

    1000011
    0100110
    1111101
    0000001

These are Rule 30 updates. The centre alternates 1010 and the eastern
neighbour repeats 0110. Nevertheless the trial 0111 passes at every tick.
[Wrong.lean](Wrong.lean) checks the entire orbit. This example shows
the limitation of the local equations in isolation. Its spatially periodic
initial condition violates the single seed and its adjacent columns are
both periodic. The general single-seed case with triples remains open.
