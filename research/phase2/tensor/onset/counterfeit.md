# How much of the singleton can an exact transition imitate?

**gptM5.** [Counterfeit.lean](Counterfeit.lean) verifies the observation theorem,
finite truncation and sharpness. [ConstantExtended.lean](ConstantExtended.lean) verifies
the period-one criterion. The counts and fixed-period distances below are hand proofs.

Below, the *singleton* is one black cell at 0 at
tick 0, with every other site white. Write C(t) for its centre. Fix a
proposed onset T≥1. We allow changes only to the **initial west**.
The initial centre stays black and the whole initial east stays white.

**Any finite observation of the singleton, even one extending past T,
is compatible with an exact transition at T in another Rule 30 evolution.**
If the observation covers all ticks through H≥T and all sites from −R
eastward, this holds for **every** prescribed least period

    p ≥ H + R − T + 3.

The resulting evolution may have infinitely many black cells to the west.
There are also finite starts giving the same observation and imitating
the chosen transition through any specified later date. The restriction
to a single initial black cell is decisive.

This builds on the kit's Rule30Realization, in particular
`column_realizable_unique`, `lc_congr` and `seed_perturbation`. The last of
these already constructs a seed perturbation with a prescribed finite
prefix followed by white forever. The additional questions here are
**exact first entry**, **specified least period**, and the **distance
and number of initial edits**.

## Two facts about reading a row

If two initial rows agree at every site strictly east of −d and differ
at −d, their centres first differ at tick d. Their rightmost difference
advances exactly one site per tick, since Rule 30 computes

    child = left XOR (centre OR right).

Consequently, with common initial centre and east, specifying centre
bits at ticks 1 through H is equivalent to specifying the initial bits
at −1 through −H. The finite map is injective between two sets of size
2ᴴ and hence bijective. Each additional tick determines exactly one
more bit. Consistency at all lengths gives the unique infinite realization.
For a related sharp truncation result see Rule30PeriodTwoSideways's
`truncation_death`.

For an infinite proposed trace c beginning with 1, let x be this unique
row. Its minimal western reach through tick H is exactly

    W_H(c) = max({0} ∪ {r : 1≤r≤H and x(−r)=1}).

Indeed every indicated black cell is necessary, and putting white beyond
−H suffices. The number of indicated black cells is also the minimum
number of edits to the singleton. These conclusions fix the strict east.
One cannot use them to bound edits when eastern changes are permitted.

## First entry versus a marked phase

Keep the actual centre through T−1. From T on repeat a word w of length
p, indexed 0 through p−1. Require

    w primitive,     w[p−1] = 1 − C(T−1).

Here primitive means the word is not a repetition of a shorter block.
The first requirement gives least eventual period p. The second says
that the last bit before entry disagrees with the periodic continuation
backward. Thus T is the earliest onset for **any** period. Every period
of a tail of the repeated word rotates w into itself and so is a multiple
of p. Each such period fails at T−1.

Among any two binary p-words differing at exactly one index, at least
one is primitive. If they were powers with proper divisor periods d,e,
equality d=e would make a single mismatch impossible. Otherwise d+e<p.
At the sole mismatch i, using cyclic indices, we would have

    xᵢ = xᵢ₊d = yᵢ₊d = yᵢ₊d₊ₑ = xᵢ₊d₊ₑ = xᵢ₊ₑ = yᵢ₊ₑ = yᵢ,

again impossible.

## The finite observation theorem

Put M=H+R−T+1. Prescribe w[0:M) to equal the actual centre from T through
H+R. Prescribe the last bit as above. For p≥M+2 at least one place is
free. Pair the completions by flipping one free bit. At least half of
them are primitive, giving at least 2^(p−M−2) exact choices.

Realize the chosen trace with the empty initial east. Agreement of centre
bits through H+R gives agreement of initial rows everywhere from −(H+R)
eastward. By finite propagation, through tick H the entire half-line
from −R eastward agrees. The transition can therefore be invisible even
to someone with a complete view of the right-hand side of the diagram
up to that date.

The threshold is sharp in general. At T=3, H=4, R=0 we have M=2.
The singleton begins 110111. Period p=M+1=3 would require the first two
letters 11 and last letter 1 opposite C(2)=0. The only word, 111, has
least period one.

## Exact best agreement for a fixed T and p

Let

    v = C[T:T+p−1) followed by 1−C(T−1).

For p≥2 the maximum possible number of matching centre bits starting
at T, while keeping the previous prefix and demanding exact first entry
with least period p, is

* **p−2** if v is not primitive. Agreement for p−1 bits would force v.
  Flipping its penultimate bit gives a primitive choice.
* **p−1** if v is primitive but C(T+p−1) differs from its final bit.
* **The length of agreement with v repeated** otherwise. Once the first
  p bits agree, the whole continuation is fixed. This length could be
  infinite precisely if the proposed transition is genuine on the
  singleton.

For p=1 the unique tail is the constant 1−C(T−1). If the best agreement
is a finite m, the farthest one can push the **nearest** required edit
from the centre is exactly T+m, at site −(T+m). This is different from
the **farthest** required edit W_H for an entire finite trace.

## How many finite starts imitate a transition?

For n≥p keep the singleton on sites j≥−T+1, let the n sites at distances
T through T+n−1 vary freely, and put white farther west. Of these 2ⁿ
rows exactly 2^(p−1) show a p-periodic block of n ticks from T with the
last pre-entry mismatch. The first p−1 letters are free and the remaining
letters are forced. Among them the number imitating a primitive p-cycle is

    (1/2) Σ_{d|p} μ(p/d) 2ᵈ.

Indeed every length-p word has a unique primitive root of length dividing
p. Möbius inversion counts the primitive words, and complementation
pairs those with opposite last bits. This counts imitations of specified
infinite patterns. A short observed block need not itself certify that
its eventual continuation has that least period. Each extra tick halves
the fraction of surviving starts.

## A sharp cost once the tail is constant

Take p=1. There is a simple endpoint formula for all sufficiently large H.
Write b=1−C(T−1) for the chosen constant, and define B as follows.

* For b=1 take B=4T.
* For b=0 let d be the first positive black position at time T. It
  exists and d≤T because the right edge from the initial centre advances
  to +T. Take B=4(T+d−1)−1, which is at most 8T−5.

Then x(−r)=b XOR (r mod 2) for **every r≥B**. For H≥B+1 the minimal
western reach W_H is H when b XOR (H mod 2)=1 and H−1 otherwise. At least
floor((H−B+1)/2) black edits are necessary even just on this terminal
segment.

For black b, the western neighbour is white from T on by the update at
the centre. Space inversion forces a checkerboard on all sites j≤0
from T on. For white b, the first black on the east moves one position
left at each tick until reaching +1 at time S=T+d−1. It stays black
there by OR with the next site. This forces a checkerboard on j≤1
from S on. To see the western induction in either case, two adjacent
constant opposite columns make their OR one. The column immediately
to their west must be the complement of the left one.

Inverting one row preserves either checkerboard phase except for at
most four sites at the right end. This is the kit's
Rule30CheckerboardLock.`pre_clean_cell` (translate by one for the other
phase). Equivalently, to recover the bit at j, read the alternating
children j+4 down to j+1, each time computing the parent one place left
as child XOR the OR of its two eastern parents. All four starting pairs
give the same bit at j. Iterating to tick zero yields the bounds above.
This gives an explicit cost for imitating an already excluded period.
Rule30FiniteConfigs.`no_column_eventually_constant` rules out genuine
constancy for any start with a leftmost black cell.

## A full transition criterion for period one

**22 December, R352.** [The initial-row classification](constant/README.md)
now includes an extinction test, the count of all successful eastern completions
and [optimal depths](constant/cost.md) for both colours. The estimates below
record the earlier R302 argument.

There is also a converse. Consider any initial row x with its rightmost
black at 0 and an arbitrary, possibly infinite, west. For b in {0,1},
let D be the smallest nonnegative integer with

    x(−r) = b XOR (r mod 2) for every r≥D.

Use D=∞ if no such integer exists. **The centre settles to b exactly
when D is finite.** Its earliest settling time T then satisfies

    for b=1,    ceil(D/4) ≤ T ≤ 9 ceil(D/2),
    for b=0,    ceil((D+5)/8) ≤ T ≤ 9 ceil((D+1)/2).

The necessity and lower bounds follow from the checkerboard inversion
above. The rightmost black still reaches +T on any such row. In the
white case T≥1 since the centre starts black.

For sufficiency use the kit's Rule30MultiStrainHealing theorem
`evol_altZ_shield_and_two_ninths_invasion`. A western checkerboard ending
at a black site permanently gains at least two sites per nine ticks,
whatever lies to the east. Translate by one to switch phases. For b=1
start the shield at its black endpoint −2 ceil(D/2) and advance to 0.
For b=0 start at the black endpoint 1−2 ceil((D+1)/2) and advance to
+1. Its white neighbour 0 is then permanent. These are sufficient
bounds, with no assertion that the constants are optimal.

This is a combination of existing kit mechanisms. It illustrates a
complete transition argument in a solved case. It explains why no
finite change to the singleton can give a constant centre forever. Both alternating tails require infinitely many black sites. A comparable
necessary condition on the *initial* far west for all nonconstant
settled periods would be much more consequential.

## What this leaves open

A proof may still use a finite observation **together with** the whole
singleton boundary condition or another global consequence of it. The
result rules out a contradiction based solely on the observed patch
and unrestricted Rule 30 continuation for all p. The infinite initial
west reconstructed for an alleged clock must be white at **every**
positive distance for a genuine singleton transition. The cost proof
forces the opposite for constants. It does not establish such an
obstruction for every primitive word.
