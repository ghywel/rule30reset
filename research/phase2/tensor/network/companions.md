# Can a single eastern flip witness a prescribed kind of arrival?

Fix the initial seed at all sites j ≤ 0. An **eastern launch** x assigns any bits to sites
1, 2, … at birth. A **companion** is such a launch with exactly the seed's centre column
forever. As a result the entire nonpositive half follows the seed as well. The seed's
empty east is one companion. Two strikingly different companions are easy to construct.

## Three launches reach exactly the same second row

In each of the following pictures the vertical bar is just after site 0.

| Initial row | Tick 1 | Tick 2 |
|---|---|---|
| …001&#124;000000000… | …011&#124;100000000… | …110&#124;010000000… |
| …001&#124;100100100… | …011&#124;011111111… | …110&#124;010000000… |
| …001&#124;010010010… | …011&#124;011111111… | …110&#124;010000000… |

The latter two have a black cell on every positive site congruent to 1 or to 2
modulo three, respectively. In the periodic region every parent triple has one black
cell. Rule 30 makes each resulting child black, then the solid black tail vanishes.
The first site at tick 1 is white in both cases, making the join work.

**These are all the possibilities** if the whole second row must agree. Write y for
the first row. For j ≥ 3 the second row is white, so y(j−1) = y(j) OR y(j+1).
Two adjacent instances imply y(j−1) = y(j). Thus y is constant from site 2.
The second-row black at +2 forces y(1) opposite. A white tail then forces the initial
east to be empty. A black tail forces the initial bits to repeat with period three,
since x(j) = NOR(x(j+1), x(j+2)) for j ≥ 1. In particular each consecutive triple has
exactly one black. The condition y(1) = 0 requires one of x(1), x(2) black.
[Twins.lean](Twins.lean) checks both constructions, [TwoBack.lean](TwoBack.lean) the converse.

The simplest gain occurs already at report date 2. For **every** launch, the first
three centre bits are 110. The next bit differs from the seed's exactly when

    x(1) AND (x(2) OR x(3)).

One flip on the empty east cannot do it. Flip +2 on the first periodic companion
or +1 on the second. A full-memory compulsory date can therefore require more than
one change to the seed even though one change to an exact companion suffices.
Only the first three eastern bits matter in this example.

[Independent computation](companions.py) through tick 512 gives 34, 36 and 27 distinct
report dates from individual flips on the three launches, respectively. Their union
has 40 dates. The first periodic companion adds 2, 21, 99, 109, 171 and 435 via flips
at +2, +8, +36, +23, +77 and +176. The second also reaches 2 and 435. These figures
concern the three specific launches. Other companions and combined edits remain possible.
Run `python3 -B companions.py` for the counts and independent scalar controls.

## A single switch for any chosen set of dates

Let A be **any** subset of report dates. For example, fix the depth, one clock
phase, one normalized record and one orientation on the original seed. Take A to be
the dates of this signed edge. For an arbitrary launch, consider the event

    E_A = the first difference from the seed centre occurs at tick v+1 with v in A.

A launch that never differs is outside the event. So is one whose first difference
is outside the selected dates. Once an exit occurs, a later mismatch cannot
change its kind. This is crucial when using the test on one graph edge.

**Theorem.** The following are equivalent, without any periodicity hypothesis.

1. A contains arbitrarily late compulsory dates, even with memory back to birth.
2. There are arbitrarily distant individual sites whose flip changes membership in E_A,
   on a suitable initial row with the stipulated west.
3. One companion x works at all distances in the following sense. For any cutoff choose
   a site j beyond it. Make a finite number of changes to x strictly **east of j**,
   producing z outside E_A. Then flipping j alone on z puts it inside E_A.
4. Some companion x has launches in E_A sharing arbitrarily long eastern prefixes with x.

Here “choose a site” means existence of a suitable j per cutoff. The companion in
(3) may depend on A. The row z after preparation can itself first differ at a
date outside A. When A is all dates, z is necessarily another exact companion.

**Proof.** The first-error theorem applies to all launches since an error at
v+1 is unchanged by truncation after site v+1. Such an error requires a white
centre at v. Indeed the earlier common centres keep the entire west identical,
and a black centre would ignore the east.

For (1) ⇒ (4), keep extending an eastern prefix by the bit for which the selected
first failures remain unbounded. At each step at least one child has this property.
The limit launch is a companion, since any one of its finite centre readings is
also made by a launch not failing until later. For (4) ⇒ (3), choose a launch
agreeing up to the cutoff with a first failure in the selected class. Restore the
companion beyond the failure time, which does not change the failure. Now start
with the companion and insert the finitely many changes in order from east to
west. At the first step entering E_A, the switch is at a single site, with all
preparation strictly farther east. The selected date at that step may differ from
the original one. Clause (3) gives (2). Finally flipping j can affect the centre
only from tick j onward. A first error before then would be common to the two
launches. Thus the selected first error in (2) is at least j ticks after birth.

[Pivotal.lean](Pivotal.lean) proves the equivalence using `FirstEastError` as the
compulsory-date predicate, with zero-based eastern coordinates in the code.
`Arrival.hit_iff`, `late_iff_limit`, `late_iff_prepared` and `late_iff_pivotal`
supply the four steps. In particular, E_A has a bounded set of pivotal sites exactly
when membership can be read from a fixed finite prefix. For the reverse observation,
if selected dates are bounded, their entire first-failure test reads a bounded prefix.

## Why preparation is part of the theorem

A simple causal control shows the logical gap. On an abstract binary launch, declare
an exit when the first 1 has another 1 immediately after it. The second 1 is the
exit tick. With no 1, or with a 0 immediately after the first 1, there is never an
exit. Exit ticks are unbounded. On the zero launch no one flip causes an exit, and
on any other never-exiting launch only finitely many flips can do so. A single
preparatory 1 placed just beyond the switch always suffices. Hence causality and
compactness alone cannot remove preparation, even for all dates taken together.

A sufficient condition does remove preparation for the set of all dates. Suppose
the closed set K of companions has empty interior. Within K, companions susceptible
to some flip after a given cutoff form a relatively open dense subset. Openness
follows from a finite failure witness. Otherwise, some nonempty relative cylinder
would have all its companions insensitive to every flip past the cutoff. Passing
to a longer prefix if needed, every finite change past that prefix stays in that
same cylinder and in K. By closedness every continuation would then be a companion,
contradicting empty interior. Intersect these open dense sets over cutoffs to obtain
a dense set of individual companions that admit infinitely many pivotal flips.
This last Baire argument is by hand. Empty interior is unproved for the seed.
A null set of companions would suffice, but would be a stronger hypothesis.

The logical distinctions matter. The kit's Rule30EntropicBorders counts freely
supplied *temporal* eastern words, whereas these alternatives are genuine spatial
launches. The K120 observation about positive-mass eastern outputs concerns a
different hypothesis from empty interior. The east-to-west insertion trick for an
ether disturbance appears in I417. Here the reference is an actual eternal
companion chosen uniformly over scales, and the switch is for a specified kind of
first exit. The kit's Rule30PeriodicRightPreimage gives the period-three black-tail
ancestry. The junction and two-tick classification above use the specific seed.
The results give a physical test for persistence of each signed edge. They do not
establish persistence of any one edge.
