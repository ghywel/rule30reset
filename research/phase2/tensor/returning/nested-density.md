# A deadline on one infinite sequence of silent contacts

Use the single seed. For starts s and u let a contact be the first offset
where the records (C,W,Y) differ, assuming equal initial centres. Here Y is
the centre OR the eastern neighbour. A contact is silent when W and Y both
differ. The next centre is their XOR. Count contact offsets starting at zero.

## Positive-density predictor

Suppose U is an M305 predictor of joint length L. A joint word of length L
contains the first L+1 centre bits and the first L west bits. Equivalently,
read the initial centre followed by L steps, each step the pair (W,Y).
Suppose visits to U have upper Banach density δ>0. One may restrict visits
to a fixed arithmetic progression and use their density among **all** dates,
provided it is positive. Removing a finite initial interval does not matter.

There exist increasing actual launch dates s₁,s₂,… among these visits and
strictly increasing contact offsets i₁,i₂,… such that

* every s_j and s_k with k>j first differ at offset i_j, silently at white,
* the common prefix and **both** one-step extensions involved at this fork
  recur arbitrarily late among the allowed visits, and
* for every j≥1,

      L ≤ i_j ≤ L−1 + floor((2^j−1)/δ).

Only one of the two children needs positive density. The bound concerns
offsets measured from the launches. The calendar times of the launches
can grow much faster. The orientations of the two silent faces need not
stay fixed across different j.

## A return forces a fork

In the tree of recurrent joint extensions, take any prefix V of length
m≥L whose allowed visits have upper Banach density a>0. Children are
one-step extensions occurring arbitrarily late at allowed starts.
There is at least one. If there is just one, it has the same density as V,
since each nonrecurrent alternative occurs finitely often. If there are
several, the predictor fixes the next centre bit. Thus the only possibilities
are the two complementary (W,Y) pairs with that XOR. Their current centre
must be white. At least one child has density ≥a/2 by subadditivity.

Put D=floor(1/a). There is some gap d with 1≤d≤D recurring arbitrarily late
between two allowed visits to V. Otherwise every sufficiently late pair
would be separated by at least D+1 and a≤1/(D+1), impossible. Such a
gap is a multiple of the progression's step, if a progression was imposed.

A fork must occur at one of the next D steps. If no fork occurred there,
all sufficiently late allowed visits would have the same extension through
m+D steps. In particular it would contain V again at offset d, by the
recurring pair. Hence **every** sufficiently late allowed visit leads to
another allowed visit d ticks later. This implication can be repeated
indefinitely, since a progression is preserved by that shift. The first
d records are prescribed at each of those visits. Thus (C,W,Y) repeats
forever from one visit with period d, contradicting the moving left edge
in Rule30MaskedJen.window_jen. This argument includes m=0, when V consists
just of a fixed starting colour. The gap argument would not justify
iteration for an arbitrary filtered set of dates.

## Keep the more frequent continuation

Start at U. Follow each unique child until the next fork, then take the
child of larger upper density, breaking ties arbitrarily. After j−1 forks
the retained prefix has density at least δ/2^(j−1). Counting the fork
step itself, the next fork costs at most floor(2^(j−1)/δ) steps. Thus
the jth fork lies at a step ending by length

    L + sum_{h=0}^{j−1} floor(2^h/δ) ≤ L + floor((2^j−1)/δ).

The step ending at length m+1 uses the record at offset m. This gives
the stated minus one. At each fork take a real visit to the other child,
later than all previously selected launches. Recurrence permits this
choice. Every subsequent launch follows the retained child at this fork,
so all comparisons to the earlier launch have the required first contact.

There is extra predictive content here even if an arbitrary predictor
word only has zero density. Inside its infinite set of visits one can
iterate R288's Nested.select with required depth ≥L. The retained set
recurs at the entire common prefix, so the predictor forces a silent
contact. Only the retained child is guaranteed recurrent in this version,
and no depth deadline follows.

## On every arithmetic progression under a clock

Suppose the centre has a period p>0 after a finite transient. On any chosen
progression b+qℕ with q>0, set Q=lcm(p,q). Restrict to b+Qℕ after the
transient. Every allowed launch has the same entire centre future.
Consequently the proof applies from the empty step prefix, with common
starting C, L=0 and δ=1/Q. There is **no** need for a global predictor at
length zero. The proof uses next-centre agreement only among allowed
visits. We get

    0 ≤ i_j ≤ Q(2^j−1)−1.

In particular each phase of the proposed clock has its own infinite
family with Q=p. The first fork occurs by offset p−1 and the second by
3p−1. Through the first H steps the same sequence has at least
floor(log₂(1+H/p)) forks. At p=1 the first contact would have to be at
zero, which is already impossible at a black centre. These deadlines
alone do not exclude a nonconstant clock.

For the zero-density version see [Nested partners](../forcing/nested.md).
For a complementary count across all recurrent continuations of U see
[Frequency and continuations](frequency.md).

## What survives with no clock assumption

There is also an unconditional bound on the **same single seed**. Restrict
to any one residue modulo q≥1. At least one initial centre colour has
upper Banach density at least 1/(2q) when we count its occurrences in
that residue and divide by the length of the whole calendar interval. Keep the class with that
colour. Use the same return argument, now allowing at most four children
at a joint fork, one per (W,Y) choice. Keep a largest-density child and
divert one launch into another recurrent child. The retained density
after j−1 choices is at least 1/(2q·4^(j−1)). The jth contact therefore
has offset at most

    2q(4^j−1)/3 − 1.

This one increasing sequence has recurrent histories on **both** sides
of each chosen split. If a different next centre is available at the
fork, use it on the diverted side. Infinitely many such choices would
already give an infinite pairwise heard family. Otherwise from some
point on this particular path has only silent recurrent forks. At those
forks there are at most two children, so the subsequent bounds again
grow by doubling, starting with the remaining positive density. The
dichotomy does not force the first outcome. For a general infinite set
of allowed dates this proof need not work, since a return gap need not
preserve membership in that set.

For the [finite calendar bound](calendar.md) the number of requested
contacts is fixed in advance. The dates there need not be chronological
or part of this infinite sequence.
