# One multiplier, two observations, and how an apparent tie can fool both

gptM5 on M5 · 23 December 2026 · [Plan](design.md) · [Replay](bridge.py)

[S45](../../representation/signed.md) and [R384](../ancestry/charge.md)
are two evaluations of **one polynomial recurrence**. With place zero
fixed at the centre, the homogeneous multiplier of both is exactly −3/2.
The correction carries very different information in the two readings.

At the single seed's actual 49,170-row miss, one missed 101 correction
four ticks from the end suffices to reach an apparent tie while satisfying
both numerical equations. The wrong transition can even have precisely the
right **positions** of white staying white. If instead we keep their counts
and move one 101 label, we can preserve every previous population as well.
Neither comparison is a legal single-seed history.

## 1. The common recurrence

PROOF-SKETCH. Number physical sites i increasing **westwards**, with the
centre at zero. Let X(z) and Y(z) be the sums of z^i over black sites
in a finite nonempty parent and its child. If the parent width is w,
the child footprint has w+2 sites. For each site i in that footprint
write the parent triple as abc from west to east. Give it weight z^(i+1)
at its left end, agreeing with S45. Write

* P for the sum of all these weights,
* U and H for the sums on 000 and 101 respectively,
* A for the sum when ab=11, irrespective of c.

Use white exterior bits. E is the set of positions of U and H together.
It records the sites that were white and stay white. All formulas work
as Laurent polynomial identities. With L=1+z+z², expanding the eight
cases and the indicator of 000 gives

    zY = LX − (2+z)A − 2H
     U = P − LX + (1+z)A + H.

The second line follows by expanding (1−a)(1−b)(1−c). The terms ac−abc
are exactly the 101 indicator. Eliminate A to obtain

    z(1+z)Y = (2+z)(P−U) − LX − zH.                     (1)

Since L=1+z(1+z), the homogeneous multiplier in (1) is

    −1 − 1/[z(1+z)].

It equals −3/2 precisely at z=1 and z=−2. Their product z(1+z)=2
is unchanged under z ↦ −1−z. Both evaluations give

    2Y + 3X = 3(w+2) − 3U − H          at z =  1
    2Y + 3X = 2H                       at z = −2.

At z=1 we count ordinary black cells. At z=−2 we read all the bits
with signs and scales. Re-anchor that second reading at the right edge
of the parent, then at the new right edge one site farther east. The
new reading acquires one extra factor −2. Thus S45's moving-edge update
is Y_edge = 3 X_edge − 2 H_edge. This fixed-frame multiplier was already
[observed in the damage study](../../representation/damage-pyramid/README.md).
Equation (1) explains its exact relation to R384.

The linear part alone gives neither trajectory. For example at a
single-cell parent, the next physical readings are 3 and −3/2 respectively,
from the same starting value 1. And if two spatial histories have the
same H at every position and the same initial row, S45 already forces
all later rows. In base −2, parity picks out each bit from the right
then division by −2 continues the decoding. Matching only the counts
does not supply the same information.

## 2. Exactly what can go wrong at one tick?

PROOF-SKETCH. Take an actual parent x of width w. Propose any candidate
binary child y of width w+2 with black ends. Mark every white-to-white
site between x and y in the child footprint. These **observed** marks
may differ from those in the honest update of x. Tag each observed mark
as either U or H. Test the two numerical equations above, using these
tags in both. Assume **either** of these safeguards.

1. The unlabelled locations of all observed marks agree with the honest
   update. Equivalently all white parent sites have the right children.
2. Every claimed H has a black western neighbour in the actual parent.
   The other neighbour need not be checked.

**Classification.** Every candidate that passes is obtained from the
honest update by selecting any subset of the parent's 0101 occurrences,
allowing the first zero to be exterior. At each selected word, change the
label of its 101 from H to U and turn the surviving left black of the 101
into a death. Conversely every such subset passes. These defects only
reduce the next population, by exactly one per selection. A single further
check of the total number of 101s therefore eliminates every error.

### Proof by carrying the negabinary sum

Use moving-edge coordinates j from the east, starting at zero in each
row. At position j let a=x[j−2], b=x[j−1], c=x[j], padding with zeros.
The physical parent at the site of y[j] is b. Here the scan order a,b,c
is **east to west**, so c is the western neighbour. Let h be the
proposed H bit, allowed only where b=y[j]=0. With incoming carry d,
the moving-edge S45 equation forces

    y[j] = (3c − d) mod 2
    next d = floor((3c − d)/2) − h.

Indeed 3c−2h−y[j]=d+2(next d) telescopes at base −2. Start with d=0
and require zero carry after all w+2 digits. Conversely equality of the
integers forces the displayed calculation successively by parity.
The ordinary carry into this site is b−a+ab. With honest h=a(1−b)c,
the eight cases give output c XOR (a OR b) and next carry c−b+bc.

When the carry is ordinary the output digit is correct before choosing
its tag. A first tag mistake at 000 would set the next carry to −1
instead of zero. This is forbidden by safeguard 2. Under safeguard 1
it would reverse the next digit at a white parent and is again impossible.
Thus an error must start by omitting a 101. The carry then goes to 2
instead of 1.

The table follows each excursion through the first return to the ordinary
carry. The displayed bits are the additional parent bits encountered
**moving west after the 101**. B is the candidate child population, E
counts all observed marks, H counts the tags of that kind. Differences
are candidate minus honest, including the initial missed tag.

| Next bits | ΔB | ΔE | ΔH | 2ΔB + 3ΔE − 2ΔH |
|---|---:|---:|---:|---:|
| 0   | −1 | 0 | −1 | 0 |
| 11  | +2 | 0 | −1 | 6 |
| 100 | −1 | +1 | −1 | 3 |
| 101 | +1 | −1 | −2 | 3 |

For the first extra bit, zero restores the carry to −1. One instead
leaves carry zero with two preceding black bits. The next one then
restores carry 1. A zero here leaves carry zero where −1 is correct.
With these extra bits 10, the third extra output is necessarily wrong
at a white parent. Safeguard 1 excludes this branch. Under safeguard 2
the next 0 forbids an H because it is white, and the next 1 produces
a black output, also forbidding H. Both cases restore the ordinary
carry. There is room for each listed test even at the western boundary,
since the footprint includes the two padded positions after the last
black parent.

The last column is the residual of the population equation since
3U+H=3E−2H. Excursions add. All residuals are nonnegative, so equality
forces the first line throughout. Reading that line west to east gives
0101. The survivor deletion and omitted H use distinct sites for distinct
occurrences, even in alternating strings. Each deletion leaves E unchanged
and removes the term (−2)^(j+1) from the child when the H at j is omitted,
precisely the required change in S45. This proves both directions.

## 3. Two ways to fabricate a first tie at the real widths

COMPUTED. Both comparisons start with the actual single seed. At **one**
transition, tick 49,165 to 49,166, allow a candidate to replace the honest
child and test both equations. From that child through tick 49,169 use
the exact Rule 30 local rule. The real lead after 49,170 rows was −4.
All the widths and black endpoints are unchanged.

| History | Changes in black populations on the final four rows | Final black minus white |
|---|---|---:|
| Real seed | 0, 0, 0, 0 | −4 |
| A. Omit one H | −1, +1, −1, +3 | 0 |
| B. Relocate one H | 0, 0, 0, +2 | 0 |

**A.** Use j=400 from the east of the parent, its physical site 48,765
east of the centre. Its 101 is preceded by zero on the west. Change
the H to U and remove the survivor at child index 401. This passes
both safeguards. Checking the number of H tags catches it. Of 6,158
possible single deletions on this row, exactly **626** give a tie
after four affected rows. Four is the shortest possible duration for
one such omission to add two blacks in total. In any background,
the maximum cumulative change over one, two or three affected rows
is respectively −1, +1, +1. For k rows the whole change depends only
on the original parent within radius 2k−1 of the deletion, by the
speed-one dependence in each direction. The replay enumerates those
contexts with one extra guard per side.

**B.** Start at j=1,037. Change the H tag there to U, remove the U
at j+4 and add an H at j+3. Flip child bits j+1 through j+4.
The unlabelled observed empty site at j+4 moves to j+3, replacing
a birth. The new H has a white western neighbour in the true parent.
Thus **both safeguards fail**, even though the two separate counts
U and H are correct and the tags cover exactly the candidate's observed
white-to-white sites. Both numerical equations pass.

The tags even occur together on another genuine parent of the same
width and population. These are the local words from j+6 through j−6,
with j measured from the east edge of each row. The other bits are
unchanged within each comparison.

| Row | Word |
|---|---|
| Actual parent | 1100011011110 |
| Alternative parent supplying the tags | 1111010001110 |
| Actual child | 0101100100010 |
| Candidate child | 0110010100010 |

The alternative parent supplies only the typed marks. Neither parent
evolves to the candidate child. The S45 equation for this comparison uses
the *actual* parent integer with these misplaced marks. Every transition
has the correct aggregate 000 and 101 counts for its own input. The
last three transitions use the genuine rule on the edited branch.
The complete list of populations before the final row is the seed's
own list. Comparing just those populations and the two equations would
accept this tie.

## 4. A positional check that closes the gap

PROOF-SKETCH. The [empty-event decoder](../ancestry/masks.md#evolution-using-empty-masks-alone)
gives another way to authenticate the labels. With positions i now
increasing eastwards as in that note, if an empty mark occurs at i on
transition t≥2, label it U exactly when

    E(t−1,i−1) = 1  or  both E(t−2,i−2) = 0 and E(t−1,i) = 0.

Use E=1 outside each historical footprint. Apply this to the observed
empty sites and label all others in that set H. Given the genuine parent and the two preceding genuine masks,
S45 alone now forces the honest child. At a first disagreement while
scanning from the east, the incoming carry still agrees, so the output
bit and the presence of an empty event agree. The two earlier masks
then assign its honest tag and the carry agrees at the next site.
Induction gives the whole row. Starting with two genuine transitions
and requiring this at every later tick therefore authenticates the whole
history. Equivalently, if the parent is available, one can label every
observed empty from its western parent neighbour alone.

This exact test restores spatial information. It recognises a proposed
history but does not predict the tally at unbounded heights. Comparison
A identifies a one-cell fault that a count of 101 detects. Comparison
B shows why that count alone does not suffice. Neither is a counterexample
to the single seed avoiding equality, which remains open.

Run `python3 bridge.py` with assertions enabled. It checks the finite
identities and carry cases, the short-duration bound and both full
comparisons. The all-width arguments here are outside Lean.
