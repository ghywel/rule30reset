# One infinite set of mutually consistent comparisons

**This part holds on the single seed with no assumption on the centre.**
Name any infinite set of allowed dates. It can consist of prime ticks,
one [prime successor chain](primes.md), or the starts of 01. The last
option is available even without primes. For any n ≥ 5 both colours occur
in [n,2n) and [2n,4n), so a rise occurs in [n,4n).

There are increasing allowed dates t₁,t₂,… and strictly increasing
depths i₁,i₂,… with the following properties.

* For every j>k, compare the launches t_k and t_j. Their first differing
  records (C,W,Y) occur at offset **i_k**, the same for every later
  partner. The centres there agree. The entire preceding records agree.
* The ordered pair of records at that disagreement is the **same pair**
  for every k and j. Thus the whole infinite family either splits west
  only, effective east only, or by cancellation.
* The tail from term k can be chosen on a common phase modulo every
  positive integer ≤ k. The initial rows can simultaneously be made
  to agree throughout the interval [−k,k] on this tail.

For example at the third launch all later partners have exactly the same
first disagreement with it. At the fourth, the earliest disagreement has
moved farther away. This conclusion is stronger than choosing an unrelated
pair separately for each depth or modulus.

## The part that can be repeated

Given any infinite pool A, depth n, modulus p>0 and cutoff N, keep an
infinite subpool with the same phase and the same first n+1 records.
This uses only finitely many colours. Take two of its starts a<b beyond
N. The moving left edge forces their records to disagree somewhere by
offset b. Otherwise matching C and Y would reconstruct the two different
left edges identically.

Keep a further infinite subpool with the same records through offset b.
At least one of a,b differs from this common prefix. Choose such a t
and its first difference i. It is later than n, with a common current
centre because the previous update agrees. All retained dates later
than t are suitable partners, with one fixed opposing face. This is
[Nested.select](Nested.lean). The new pool is again infinite, **the exact
hypothesis needed to run the selection again**.

Before each selection one may also keep an infinite class of identical
finite row windows. Apply the step recursively with increasing depths,
cutoffs and moduli k!. There are only finitely many ordered pairs of
faces. Retain the infinitely many steps using one pair and renumber.
All stated inequalities and phase conditions persist. The iteration and
the following spatial consequences are hand arguments. Lean checks the
reusable selection step.

## What that means spatially

One can arrange that, for each k, all comparisons with later members
also have the same nearest western and eastern difference distances g_k
and h_k, both increasing. Here is the small extra argument. After fixing
t and its partner pool, an infinite subpool might converge on one whole
half-row of t, leaving no finite common distance. Avoid this issue before
choosing t. Take four candidates a<b<c<d and first retain an infinite
subpool agreeing both on the first d+1 records and on [−d,d] of the row.
At most one candidate matches the common records, since any two differ
by d. At most one matches the common western half-window and at most one
matches the common eastern half-window, since their black edges differ.
Thus a candidate remains that avoids all three exceptions. Then request
the next radius larger than both distances just fixed.

If a clock exists, discard finitely many terms so that it has started
and all the remaining dates have the same phase. Every first difference
must cancel at white, i_k=g_k−1 and h_k ≤ g_k. Each comparison is now
a [pressure calculation](pressure_exact.md) with a known endpoint.
For a short clock the finite lower bounds on g_k−h_k apply to the
whole remaining sequence. This argument alone gives no upper bound
on the head start available to the east.

## First contact versus eventual detection

There is a second selection that reads the centre alone. If it is
aperiodic, two distinct starts can never have identical centre futures.
Use the spatial selection above with five candidates, taking the extra window through all ten pairwise first
centre disagreements. This fixes the first centre disagreement with
every later partner too. The resulting delays after first contact can
depend on k with no upper bound assumed. Conversely an infinite family
whose centre futures are pairwise distinct rules out any clock, since
a clock has at most transient plus period many futures.

This last equivalence explains why the argument cannot simply wait for
the signal to get through. Finiteness of that waiting time for every
pair is exactly the missing aperiodicity input. The unconditional result
fixes a first contact, at every depth requested, in a single nested
construction. The [family and cost tests](families.md) look for evidence
that forces contact itself to be audible.
