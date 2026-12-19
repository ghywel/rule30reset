# What can the east explain if the centre may react to it?

Write C for the centre, W for the western neighbour and Y = C OR E, with E the eastern
neighbour. Then C(t+1) = W(t) XOR Y(t). Consider any one physical Rule 30 orbit.
Let p_Z(n) count its distinct n-tick words of the triple Z = (C,Y,W), and p_L(n)
its distinct length-n western prefixes on sites −1 through −n. We can count either
over all dates or from any common cutoff. No period is assumed.

## A predictor with arbitrary mistakes

Allow a deterministic predictor with K states to see the current C and Y
and predict W. Reveal W after prediction and allow any update using the state
and the triple. Write e(t) for the XOR of the prediction and W(t).

**Word bound.** With p_e(n) the number of distinct length-n error words,

    p_L(n) ≤ p_Z(n) ≤ 76 K p_e(n) (31/25)^n.

The first inequality uses westward reconstruction. C and W give successive
columns to the west by x(t,j−1) = x(t+1,j) XOR (x(t,j) OR x(t,j+1)).
For site −n only n dates of C,W are needed. For the second inequality
fix the predictor state, C on the first date and the whole error word.
Now C at each tick is chosen using only previous Y readings. Indeed knowing
Y at the current tick gives the prediction, the error gives the actual W,
and then C(next) and the new predictor state are known. The possible Y words
for **any** such choice of C are at most 38·(31/25)^n by the calculation below.
They determine the whole triple. The factor 2 accounts for the first C.
If the initial state already records C, drop the factor 2.

This bounds a rate of unavoidable prediction errors. In bits per tick,
the joint word growth rate is at most the error word growth rate plus
log₂(31/25), which is less than 0.311. A uniform upper error frequency δ ≤ 1/2
on long windows gives error word rate at most binary entropy H₂(δ), by the
binomial count. A small average on initial prefixes alone need not do so.

There is a pointwise version. For a fixed n-bit east prefix and each choice
of state, initial C and error word, there is at most one n-bit western
prefix. Indeed the given eastern bits and the progressively chosen driver
determine every Y by finite propagation. Thus the multiplicity above any
one eastern prefix is at most 2 K p_e(n). The same bound holds over any
class of east prefixes giving identical mask responses to every driver of
length n. Equality of responses to prechosen drivers carries over to
adaptive ones by induction up to the first alleged difference.

## A sufficient test for a visible split

A particularly strong split has arbitrarily long *joint* agreement before
the last tick. For every h, modulus p and cutoff N it asks for late dates
in the same phase modulo p with identical previous h triples, identical C
and Y now, and different W now. It gives different next centre bits, so
it rules out an eventual centre period. Equivalently a single pair of
terminal triples works across these requirements. If each pair failed,
take the maximum of its cutoffs and history lengths and multiply its moduli.

If this split fails, for some h,p,N the last h triples and clock phase,
together with current C and Y, suffice to predict W without mistakes from
then on. This is a finite predictor. Consequently either of the following
forces the split, even without proposing a period.

* The ratio p_L(n)/(31/25)^n or p_Z(n)/(31/25)^n is unbounded.
* One eastern prefix of length n occurs with unboundedly many distinct
  western prefixes as n varies. The eastern word may vary with n.

Deleting a finite initial segment costs a bounded number of words at each
length. Neither sufficient test has been established on the single seed.
The kit's fixed-centre seven-cell bound gives a smaller exponent when the
drive is specified in advance. It does not allow a fresh choice of C from
earlier Y on every branch. The present bound targets a particular visible
split and quantifies prediction errors. See Rule30SevenCellChannel,
Rule30FreeRightWords, Rule30EastChannelCapacity, Rule30Orbit.Leading and
Rule30DrivenRightCode for related counts and comparisons.

## Adaptive calculation

Use sites +1 through +8 with an arbitrary bit at +9 at every step. This
enlarges the set of physical paths. Let S be the nonempty set of possible
eight-bit rows consistent with a history so far. Initially all 256 rows
are allowed. Update each row with driver C and either exterior bit. When
C = 0, separate the possible successors into A and B according to the
old +1 bit, which is Y. When C = 1, the observation Y = 1 is automatic
and all successors form one set D. The exact maximum number of output
words for a horizon n in this enlarged model obeys

    V₀(S) = 1,   Vₙ(∅) = 0,
    Vₙ₊₁(S) = max(Vₙ(A) + Vₙ(B), Vₙ(D)).

The maximum precedes the observation. The next decision can be made
independently on each branch. This allows more decisions than the
particular predictor may realize.

To keep the computation small, let a be covered by b if their low bits
agree and for each driver, each successor of a is covered by some
successor of b under that same driver. Starting at equal low bits,
repeated deletion gives the largest such relation. It is reflexive and
transitive, since the identity and the composite of two simulations are
simulations. Any prescribed finite path from a can be matched from b
with the same driver and observations. This also covers adaptive drivers.
Quotient mutual coverage and retain maximal elements of each S. The
resulting set has exactly the same finite output languages as S for every
policy. Applying the reduction after each update preserves the recurrence.

[feedback.py](feedback.py) finds 534,644 nonempty reduced subsets reached.
Set w = V₇₉. The script checks on each of these subsets with integers

    3,220,100 ≤ w ≤ 119,824,658,
    25·max(w(A) + w(B), w(D)) ≤ 31·w(S).

By monotonicity and homogeneity, Vₙ(S) ≤ (31/25)^n w(S)/3,220,100.
The weight ratio is below 38. The script compares every eight-bit update
to a scalar rule and checks the optimized and unoptimized algorithms
against direct recursion through 20 ticks for widths one through five.
Run python3 -B feedback.py with assertions enabled. The weights and the
bound are computational, with a hand proof of the reduction. No Lean
claim is made.
