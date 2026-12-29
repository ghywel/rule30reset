# How long can a change hide before a return?

[Overview](README.md) · [Sixteen quartets](sites.txt) · [Full-row replay](certificate.txt)

## Two ticks

KERNEL CHECKED. Use physical sites increasing westward. Write F for the
actual update, optionally clamped on the east. Start at X, claim the
middle row B, and finish at the genuine Z = F(F(X)). Let

    d(j) = B(j) − F(X)(j)
    g(j) = Z(j) − F(B)(j).

The errors refer to **different parents**. In each transition, require a
correct child at every white parent and no two adjacent survivors. At a
wall, X is zero on j < 0, and the update holds those sites white.
Group d(j) with g(j−1). Let p(j) count the +1s in this pair and q(j)
the −1s. Then

    p(j) ≤ q(j+1)                                           (3)

at every site. A spurious additional black must be paid for by a missing
one one slot farther west. The shift in the grouping accounts for the
growing edge. The two payments can be in different ticks.

[Return.lean](Return.lean) proves (3) by the local table. The inputs are
five original bits, one more eastern bit of the true first child, and
four proposed first-child bits. Only two white implications on the first
tick, two neighbouring survival exclusions, and one of each condition
on the second tick are needed. The first clamped site has its own shorter
table. This is a bounded local verification followed by an unrestricted
sum theorem.

Index a finite interval of slots by i = 0,…,n−1 and take q(n)=0 just
outside it. For a full history include all errors. Multiplying (3) by
i+2 and summing gives

    Σ (i+1) q(i) ≥ Σ (i+1) p(i) + Σ p(i).

Equality of the two **weighted** totals alone forces every error to
vanish. The Lean theorem `rigidity` states the conclusion for B on the
interval. With the correct middle row, the second step is fixed already.
Correct mass and first moment at each step imply this hypothesis, since
the weights on each row are affine functions of physical position. The
proof needs neither a periodicity assumption nor residue classes.

Mass alone can miss a return. In east-first integer notation with child
bit zero at the new eastern edge, use 3 → 11 → 51. The genuine first
child is 13 and its child is 51. Both proposals have errors +1 at slot 1
and −1 at slot 2. The first moment detects the displacement.
See [the census](third.txt) and [the two-step graph](return.txt).

Removing isolation also changes the answer. In a true seed row use two
00100 and two 01100 patterns from the west at equal pair sums in one
sixth. Flip their central outputs. Both adjacent outputs are black, so
the flip affects only one child on the next step. A second edit there
restores the true history. The extra survival is adjacent to another.
[crop.py](crop.py) verifies such choices at every date from 1,682 using
the first 1,299 positions, periodic from 1,693. This is a sufficient
cutoff for that recipe. [Certificate](crop.txt).

## Three ticks

PROOF-SKETCH with independent finite checks. The endpoints now agree
three ticks apart. A single local alteration will suffice as a building
block. Read a genuine parent from **west to east** and look for

    0 1 1 c 1 0 0 0 0
            ↑
         edit here on the next tick

Here c is either 0 or 1 and the arrow is under the black immediately
east of c. On the first step flip that site's true child. Take a genuine
step on the altered row. On the third step output the original true row.
Both intermediate rows differ. Number slots from the moving west edge,
with j the start of the nine-letter pattern and s = 2c−1. All differences
below are proposed minus true.

| Transition | Error against F of the proposed parent | Row difference against the original history |
|---|---|---|
| First | s at j+5 | s at j+5 |
| Second | none | s at j+5 and −s at j+7 |
| Third | s at j+7 and −s at j+9 | none |

One way to verify the table is to work from the opposite edge. Let i be
the **east-first** index of the first flip in the new row. In increasing
east-first indices the parent from i−5 through i+3 is `00001c110`.
Write y for the true first child and u for the altered one. From i−3
through i+3 they are

    y     0 0 1 (1−c) 0 0 1
    u     0 0 1   c   0 0 1.

The next rows from i−1 through i+3 are

    F(y)  1   c   1 (1−c) 1
    F(u)  1 (1−c) 1   c   1.

At step three only i and i+2 differ against F(F(u)), with errors −s
and s. They are above black parents, flanked on the true third row by
zeros at i+1 and i+3. A survival at i cannot border another to its
east either. If F(u)[i−2] is black the third child at i−1 is zero.
On the first step the eastern neighbour was white in the parent and
the western child is zero. This verifies the white-site and isolation
conditions on all three transitions. The last formula converts back
to the west-first table since the frame grows by two per tick.
[embed.py](embed.py) also checks all 2,048 assignments of c and the
two five-bit outside margins. Starts at least 12 apart suffice for
independent changes.

### A four-site return in the actual seed

Take a < b < c' < d in the same residue class mod 6. Require
a+d = b+c' and use the same sign on a,d and its opposite on b,c'.
For example at t = 44,496 the starts from the west are

| Start | 6,180 | 8,820 | 15,648 | 18,288 |
|---|---:|---:|---:|---:|
| Middle bit | 0 | 1 | 1 | 0 |
| Edit | −1 | +1 | +1 | −1 |

Both pair sums are 24,468. The error polynomial of the starts is

    P(z) = ± z^a (1−z^(b−a)) (1−z^(c'−a)).

Both factors vanish at all sixth roots of unity. Equivalently every
sixth has signed mass zero and first moment zero. The three transition
errors are z^5 P, 0 and z^7(1−z²)P. The intermediate row differences
are z^5 P and z^5(1−z²)P. All pass separately. There are four
illegal sites on the first tick, zero on the next, then eight on the
last. There is no damage left at the third endpoint.

The same cancellation works even if we compare the four **event**
totals with the genuine history on each tick. The first edited child
trades survival against death. On the second update the changing
parent/child pairs occur at i, i+1, i+2. The middle child is always
black, and the outer parents are fixed black and white respectively.
Only the 000 label can change, at i+2. On the third update the changed
parents at i+1 and i+3 in the child frame have white children and black
flanks, trading 101 labels against deaths. Each changed event indicator
is therefore a translate of the same signed stencil, up to sign.
This matches counts and dipoles, **not** all individual event positions
in the two histories. White parents are updated exactly within each
history. [events.py](events.py) compares the histories site by site.

### Why a finite computation suffices forever

COMPUTED. With the west edge in bit zero, the next word is

    (x << 2) XOR (x OR (x << 1)).

Thus the first K bits close under the update, because a shift to the
left in a machine word never brings a higher bit down. The true seed's
first 33,169 bits at t = 44,481 equal those at 44,497. Determinism gives
a 16-tick period of that prefix forever. Each line of [sites.txt](sites.txt)
lists the time residue followed by four starts whose windows lie inside
the prefix. [certificate.py](certificate.py) independently generates
complete rows in the opposite orientation. It verifies the prefix
equality, the four words and all three transitions on 16 consecutive
dates. [Output](certificate.txt). The cutoff is sufficient, with no
minimality claim. Disjoint time intervals can be chosen independently
because each alteration ends at the true row.

### Any finite list of periodic moments, if the start is free

For a common period m and degree D, use spacing L divisible by m and
at least 12. Prescribe the two patterns at j = j₀ + Lk for
0 ≤ k < 2^(D+1), choosing the sign by the parity of the binary digit sum
of k. These prescriptions are disjoint. Up to sign their polynomial is

    z^j₀ ∏_{r=0}^D (1−z^(L·2^r)).

Every m-th root has multiplicity at least D+1. This is the usual
equal-sums-of-powers construction applied to two opposite local errors.
It gives a three-tick return for arbitrary finite starts chosen this way.
Place the words away from the ends with white margins. The same example
works far from a clamped wall. The all-orders construction here does
not establish higher-order returns for the single seed. The independent
[random controls](events.txt) cover degrees 0 through 4.
