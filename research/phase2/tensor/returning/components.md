# Which exceptions can a permanent predictor tolerate?

Call the centre C and its western neighbour W. The effective eastern input
Y is the centre OR its eastern neighbour. Rule 30 gives C(t+1) = W(t) XOR Y(t).

A k-step joint history U fixes k+1 consecutive C bits and k W bits. A visit
is an actual seed start carrying U. A word is recurrent if it has visits
after every cutoff. M305 calls U a **predictor** when it recurs and every
recurrent extension fixes the next centre bit across **all** its visits,
including early ones. The extension can have the same length as U.
An extension that occurs only a few times need not fix that bit.

## The graph of visits

For a fixed marker U use one vertex per visit. Compare two starts in order

    C₀, C₁, W₀, C₂, W₁, C₃, W₂, …

Connect the starts when a centre bit distinguishes them first. We call
this an audible difference or a heard edge. If W distinguishes them first,
the corresponding next C is already equal. Both W and Y have changed,
and the current centre must have been white. The edge is absent.

**For a recurrent U the following are equivalent.**

1. U is a predictor.
2. Every fixed visit has only finitely many heard neighbours.
3. Every connected component is finite.

The number of exceptional neighbours can depend on the visit. No common
bound is required. A predictor with infinitely many visits can still have
heard edges. The special case in M305 where every word recurs removes
even these edges.

### Why the components have this form

Take a visit t with at least one neighbour. Find the earliest offset m
at which any other visit agrees with t for m full joint steps but produces
a different C at offset m+1. All visits with this m-step prefix constitute
one whole component.

* They divide into two nonempty groups by the next centre. Every cross-pair
  is heard. Thus two vertices in this class have distance at most two.
* An edge from this class to an outsider would have to occur at an earlier
  centre decision. The same decision would already separate t from the
  outsider, contradicting minimality.

A predictor forces this prefix to be nonrecurrent since it exhibits both
next colours. Consequently the component is finite. Conversely if prediction
fails, some recurrent extension has both next colours among actual visits.
At least one of the colours occurs arbitrarily late there. Fix just one visit
of the other colour, even if it is unique. It has infinitely many neighbours,
**all at one identical contact offset**.

[Components.lean](Components.lean) proves the component structure, finite
containment and the exact equivalence with finite degree. In particular
`fixedStar` fixes the one early visit and the one contact offset. This
answers a quantifier question. It is enough for one exceptional occurrence
to face an unlimited supply of partners. Neither every word nor both sides
of that disagreement need to return.

The conclusion has another consequence. Take any finite set of pairwise
silent visits to a predictor. Every sufficiently late visit is silent
against all of them, since the union of their neighbour sets is finite.
Thus that particular set can be extended indefinitely.

## How to grow an audible family

Suppose a recurrent U has no predictor among its recurrent extensions.
Apply the previous argument to U. Take one dissenting visit. On the side
with arbitrarily many visits, retain an infinitely recurring choice of
the current W too. This gives a longer recurrent joint prefix. Every
visit in it is heard by the chosen visit at exactly the same offset.

The new prefix is still inside U. So the identical hypothesis holds
again. Repeat. [Growing.lean](Growing.lean) constructs actual starts aᵢ and
strictly increasing contact offsets mᵢ. For each i and every j>i,

    the launches aᵢ and aⱼ agree for mᵢ complete joint steps,
    C(aᵢ+mᵢ+1) differs from C(aⱼ+mᵢ+1).

Every pair in this **one infinite family** is therefore heard. Construction
order need not be chronological. The starts are distinct, so one can take
an increasing subsequence. The contact property survives. This strengthens
M305's conclusion on the same hypothesis. Eventual periodicity would give
only finitely many different centre futures.

## A way to use finite observations

Two actual visits a,b provide a particularly small certificate if they
hear each other and every visit hears at least one of them. If U recurs,
at least one of a,b has infinitely many neighbours. If it does not recur
it already fails the definition of a predictor.

The first case is immediate when a,b split on the next centre. In the
second case suppose Y is forced by U and a,b agree on the next centre
but disagree one tick later. A third visit either disagrees immediately
or has the same next centre. In the latter case it must have the same W
by XOR, so the disagreement one step later is audible with one of a,b.
These are `direct`, `delayed` and `pairExcludes` in Components.lean.

[Ten-step coverage](ten.md) finds such a pair for **every** feasible U
of length ten. [Eleven steps](eleven.md) tests the next level and the
limits of using this argument as an induction.
