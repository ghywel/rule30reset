# A calendar deadline for any finite number of contacts

This is a single-seed result. It uses the position of the expanding left
edge. It is stronger than waiting until a word turns up again in the
infinite future. No density or recurrence assumption enters the proof.

**Suppose the centre repeats with period p throughout the finite interval
[A, 2A + 2ʰp], with h≥1.** Among launches in this very interval congruent
to A modulo p there are h+1 distinct dates t₁,…,tₕ₊₁ and h strictly
increasing offsets i₁,…,iₕ. For each j≤h, the first differing record
between tⱼ and **every** later member of the list is at iⱼ. It is a white
cancellation and

    iⱼ ≤ p(2ʲ−1)−1.

All the readings, including the next centres, lie in the given interval.
The list is in order of contact depth. Its dates need not be chronological.
A finite prefix of a periodic tail therefore comes with a finite test at
every requested depth h. The lists for different h need not be compatible.
[One infinite list](nested-density.md) has a different proof.

## The shift that makes a split arrive earlier

The record at time t is (C,W,Y), where C is centre, W is west and
Y is centre OR east. It determines the next centre by W XOR Y.
Take two visits a<b sharing a marker of m complete records and the
same initial centre. Write d=b−a. Their first different record has
offset k with m≤k<b. Otherwise their C bits through b and Y bits through
b−1 would agree, contrary to the kit's Rule30MaskedJen.window_jen.

Set

    i = m + ((k−m) mod d),     u = b + k−i.

Keep a fixed. The new second launch u is on the same progression and
the pair a,u first differs at i. To see this, the original record string
from a agrees with its d-shift before k. For j≤i, the record at a+j
therefore agrees with the one at a+j+(k−i), by repeated steps of d.
Comparison with u+j is now the original comparison at j+(k−i). In
particular the two records at contact are **unchanged**, and u+i=b+k<2b.
Even when m=0 the launches still agree on initial centre. At i=0 this
follows from agreement on the preceding record if k>0, or from the
original initial centres if k=0.

On the seed, launches 169 and 175 first differ at offset 7. Keep one
record. Launches 169 and 181 first differ at offset 1. The later contact
is at the very same calendar tick 182 in both comparisons.

[Shift.lean](Shift.lean) verifies the first-difference bound and the
exact shift. The following iteration is a hand argument.

## Any collection of visits, even an irregular one

Take at least 2^(h−1)+1 visits to one L-step marker in [s,B], all in
one residue modulo q≥1. Put D=B−s. Using observations only through
tick 2B, either find an audible pair visiting that marker in the same
residue, or construct a list of h+1 launches as above, all visiting that
marker in that residue, with silent contacts at

    L ≤ iⱼ ≤ L−1 + sum_{v=1}^j floor(D / 2^(h−v)).

New launches may be later than B. This matters for a marker with just
one observed branch. To construct the list keep a pool of original
visits, starting with all of them, and a common prefix of length m=L.

1. At stage j there are at least 2^(h−j)+1 visits left. Two consecutive
   ones have gap d≤floor(D / 2^(h−j)). Apply the shift to just these two.
   Add the new launch temporarily. It shares the m-step prefix.
2. The enlarged set has a first fork at some offset f in [m,m+d).
   Every original visit has date ≤B and f<b≤B. The added visit satisfies
   u+f≤u+i<2B. Thus every next centre at this fork is known by 2B.
3. If two next centres differ, these give the audible pair. Otherwise
   the common current centre must be white. All records at the fork
   have the same XOR and there are exactly two possibilities. Keep the
   larger group **among the original pool** and select one launch from
   the other group in the enlarged set. Record its date as tⱼ and f as iⱼ.
   Throw away the temporary addition from the pool even if it belongs
   to the retained group.
4. At least half the original pool remains. This suffices for the next
   stage with m=f+1. All later choices, including new shifted dates,
   preserve this prefix. Finish by taking any retained visit.

The offsets follow by summing the bounds for d. At the very last stage
only one retained visit is needed. For the stated periodic interval take
s=A, B=A+2^(h−1)p, q=p and L=0. Use every pth launch up to B.
Periodicity prevents the audible outcome and supplies the common initial
colour. The sum then gives p(2ʲ−1).

## An unconditional version and its limit

With no clock, start from 4^(h−1)+1 visits to the same marker. Omit
the audible stopping test and retain a largest of at most four groups
at each split. This gives a nested list of actual contacts with 4 in
place of 2 in the sum. For any A,q take 2·4^(h−1)+1 consecutive launches
spaced by q from A, then choose a majority initial colour. The result is

    iⱼ ≤ 2q(4ʲ−1)/3 − 1,    final reading ≤ 2A + 4ʰq.

The contacts can be silent. Even a predictor can have early audible
pairs in its finite components. Thus the binary test's audible outcome
alone need not refute a predictor. It needs an opposing recurrent
continuation as in the [fixed-visit test](components.md).

One useful consequence without a frequency hypothesis is that if the
original marker recurs, then the **one shifted pair** has a member
opposed by arbitrarily late visits at a common offset in [m,m+d).
Keep infinitely many visits agreeing through i, then compare with the
two members. At least one differs by i. A predictor forces this first
contact to be silent, since its shared prefix has infinitely many visits.
The second visit of the next retained word may have a much larger gap.
No uniform calendar bound for that infinite iteration follows.

[calendar.py](calendar.py) independently evolves the seed and checks the
shift, both finite algorithms and every cross-pair in each returned list.
For example the two-step visits 74,84,154,169,199 give the silent list
169,74,154,84 with offsets 2,3,4. Run with assertions enabled and compare
[calendar.txt](calendar.txt).
