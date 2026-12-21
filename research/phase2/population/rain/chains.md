# How much rain needs a twin?

**PROOF-SKETCH. Hand proof.** A single `101` can appear without twins. A long chain
of lives can also go without them, provided each new `101` lasts just
one tick. **Two overlapping triples `10101` in a row of the single
seed require at least one twin in their shared history.** The twin
may have been born earlier, farther west.

Count the birth tick in a lifetime L. The number of extra ticks is L−1.
Follow [R325's chains](../lifetimes.md). A life born at site j on tick b
dies on the first white tick d = b+L. Its successor, if present, is a
life at j+2 born while the first is still black and dying on tick d+2.
A link with the same birth tick is a **twin**. A link with a later birth
tick is a **transfer**. All links point east and there is no branching.
The single seed's roots have L = 1 or 2. With an arbitrary starting row
there may also be long black lives already present at time zero.

## One triple and a whole chain

[The local rule](Rain.lean) gives the four possible parent windows
of a child `101`, reading one extra site at each end.

| Five parent bits | What happened at the three sites |
|---|---|
| `10001` | Two births with an unchanged white between them |
| `01100` | A survivor, a death and a birth |
| `01010`, `01011` | Two survivors with an unchanged white between them |

Once present, a `101` stays at the same sites until its western
black dies. The eastern black then has two ticks left, counting the
death tick of the western one. Thus every new triple at sites j through
j+2 gives a link. A triple born with its eastern life of length L
lasts precisely L−2 ticks. On the last of those ticks the row from
j−1 through j+2 is `1101`.

Conversely, [the alternating suffix criterion](../lifetimes.md)
puts a `101` at the birth of every life of length at least three.
Its western black is its unique predecessor. To test whether a life
has a successor, inspect its **last black tick**. The four bits from
j−1 through j+2 are `1101` exactly when there is a successor. The
three endings `1100`, `1110`, `1111` finish the chain.

An entire active chain in one row reads `1`, `101`, `10101`, and so on.
Indeed birth times are nondecreasing along a chain and death times
increase strictly, so the lives present form a consecutive segment.
Every `101` joins two such lives. Taking the maximal patch counts each
active chain exactly once, including those with just one life present.
Thus the number of active chains equals the black population minus
the number of `101` occurrences, counting overlaps.

## What starts a chain with at least one link?

A W birth has parent neighbourhood `100` and an E birth has `001`.
These are the western and eastern ends of a white gap. Let Δ denote
the successor's birth tick minus its predecessor's. For every link,

    L(next) = L + 2 − Δ,       0 ≤ Δ < L.

A W birth cannot have Δ = 1. If the next two parent bits east of
`100` are a,b, the two bits east of W on its birth row are a and
(a OR b). The `01100` needed for a transfer on the next tick would
require that pair to be `10`. An E birth cannot be the western twin.
The founder has no successor, as its last black row is `111`.

Consequently a root can recruit a successor in just two ways.

* **Twins at birth.** A W root comes from `10001`, with the western
  parent black run of length one or at least three. If that run has
  length two the W itself has a predecessor, so these twins extend an
  older chain.
* **A transfer one tick later.** An E root must have L = 2. The four
  parent sites ending at j are white and the next is black. Read the
  birth row from j as `11` followed by G whites and then another black,
  allowing G = 0. There is a transfer precisely for G ≥ 2. Equivalently
  the parent from j−3 through j+4 reads `0000111*` or `00001101`.
  The star is free. These tests follow by applying Rule 30 once.

## The first twin or the end is determined by one gap

For that E root let

    n = floor((G+2)/4).

Exactly n W transfers occur before the first twin or the end. Their
sites are j+2i and their birth ticks are b+2i−1 for i = 1,…,n.
Each has L = 3. If G is 3 modulo 4, the last W **also** has a twin
born at that same tick. For every other residue the chain ends there,
or at the root if n = 0.

To prove it, the first transfer consumes two whites of the gap. The
next black across the gap advances one cell west and the new W is one
cell east of the old gap's western boundary. So W faces G−2 whites.
A W with L = 3 has just two possibilities for a link.

* One white to its east means `101` at birth. Since W is new this
  must be a twin.
* Otherwise a transfer needs Δ = 2. It occurs exactly when the first
  four sites to its east are white at birth. Indeed, one step later
  the word starting at W must be `1100`. Applying Rule 30 with W black
  gives that word precisely from `10000`. Its western neighbour one
  tick after birth is white because W still has two ticks left.
  Two steps consume four whites and give another W of length three.

Thus successive W births face gaps G−2, G−6, G−10, … until the
remaining gap is 0, 1, 2 or 3. This proves both assertions.

A finite parent consisting of **4n−1 consecutive ones** surrounded
by white gives G = 4n−2 at the new left edge, for any n ≥ 1.
It produces exactly n transfers and no twins in that chain. Hence
the length of a chain without twins has no universal bound over
padded parents. This construction gives no unboundedness theorem for
the single seed. There one would need the corresponding gaps to occur
on its own rows.

## Counting the twins required for a wide stripe

Let T count the twin links up to and including the link into a given
life. For every single-seed life, and every chain beginning with an
actual short birth,

    L ≤ 3(T+1),       extra ticks ≤ 3T+2.

Indeed the root contributes at most two ticks. Each twin contributes
two more. A transfer from a W cannot increase L. A transfer from an E
adds at most one, and the only E lives are a possible E root and the
eastern member of each twin. This accounts for at most T+1 additional
ticks.

An alternating patch of m black sites, starting and ending black,
forces at least 2m−1 remaining ticks at its eastern site. So its
ancestry contains at least max(0, ceil((2m−4)/3)) twin links.
For `10101` this requires one twin. For `101010101` it requires two.
A long initial stripe supplied at tick zero need not have this history.

**Sharpness over finite parents.** One can reach L = 3(T+1) for
each T. The growth mechanism is the known four-site advance of
a checkerboard front. See [K138–139, including the credits to Cappallo
and Quint](../../alternating-suffix/README.md#3-the-lock-costs-exactly-one-bit-per-cell-of-width-exact).
Here is a finite construction to ensure an actual E root.

At an E with at least two ticks left, the prefix `110001` starting
there creates a W transfer two sites east and its twin four sites
east on the next tick. Their lifetimes exceed the E's by one and
three respectively. Repeating this T times from an E of length two
and taking the next W gives equality. Count T up to that W, even
when it too has an outgoing twin.

To arrange the repetitions, use either prefix `1100011110` or
`11000111010`. A prescribed finite word y starting this way can be
lifted to a parent word x starting the same way four sites farther
west. Index each word from zero. Choose the two far eastern parent
bits freely and solve from the last child bit down to i = 2 by

    x[i+3] = y[i] XOR (x[i+4] OR x[i+5]).

Then x[5] must be 1. Otherwise y[2…4] = 000 forces x[6…9] = 0000,
and y[5…7] = 111 forces x[10…12] = 100. The next child letters
would have to start with `10` or `010`, both impossible since a
first 1 there must be followed by another 1. Now y[2…4] = 000
forces x[6…7] = 11. If x[8] = 1, y[5] forces x[9] = 0. If x[8] = 0,
then x[9] = 1 and y[6] forces x[10] = 0. With x[0…4] = 11000 the
parent has one of the required prefixes and y[0…1] = 11 as desired.

Lift T times and then once more to create the root. On this final
backward step set x[1] to zero, which affects none of the prescribed
child sites. Now x[1…5] = 00001 gives that first E its length two.
Pad the finite parent with white outside the chosen word.

## A bound at the other end

**The last life has at most nine black ticks.** The kit's
[Rule30FiniteBlackRuns.nine_black](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean#L98-L105)
puts `01` immediately east after nine consecutive black ticks.
A tenth black tick therefore gives a link. This is the same local
mechanism used in [Rule30PulseRelay](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30PulseRelay.lean).

If a terminal life lasts exactly nine ticks, its final black row must
read `11100` from j−1 through j+3. Indeed the next eastern pair is
`01`, the current one cannot already be `01`, and Rule 30 then
forces `100` immediately east. A new W at j+2 is born on the very
tick d that j dies. Its length is two. Their death coordinates d−j
agree but their lives do not overlap, so this starts a different chain.

## Examples from the single seed

Each row of this table is a complete chain. Start at the given site
and move two sites east per entry. A repeated birth tick marks twins.

| First site | Birth ticks | Lifetimes including birth | Observation |
|---:|---|---|---|
| −2 | 2, 3 | 2, 3 | The first transfer |
| 1 | 5, 5 | 1, 3 | Twins alone, no `10101` |
| 23 | 47, 48, 50 | 2, 3, 3 | G = 6, two transfers and no twin |
| 27 | 43, 44, 44, 45 | 2, 3, 5, 6 | G = 3, a transfer and twin together, then another transfer |
| 7 | 115, 115, 116, 116, 117, 117, 118, 122 | 2, 4, 5, 7, 8, 10, 11, 9 | The sharp terminal case at site 21, followed by a new root at site 23 on tick 131 |

## Independent fair parent as a comparison

Sample roots by **birth position** in the child of a row of independent
fair bits. Count only roots with at least one successor.

* A W twin start has rate (1/32)(3/4) = 3/128 per site. The first
  factor is `10001` and the second excludes the preceding black run
  of length two.
* An E transfer start has rate 3/256 by the two parent patterns above.

Thus two thirds start with twins. To count chains ever containing a
twin, condition first on an E root of length two, before requiring a transfer.
The black run immediately east in the parent has length r with
probability 2^(−r), r ≥ 1. The next white gap independently has
length one with probability 1/2. That single white suppresses the
next W birth, giving G = r. Otherwise G = r−1. Consequently

    P(G = 0) = 1/4,     P(G = g) = 3·2^(−g−2) for g ≥ 1.
    P(G ≥ 2) = 3/8,     P(G ≡ 3 mod 4) = 1/10.

Among starts by transfer, (1/10)/(3/8) = 4/15 eventually include a
twin. **Of all nontrivial chains, 34/45 include a twin and 11/45 do
not.** Among the latter the number n of transfers has probability
15/16ⁿ for n ≥ 1. Indeed its three possible gaps are 4n−2, 4n and
4n+1, so increasing n by one divides their combined weight by 16.
These are exact fair-parent proportions. The single seed need not
share them.

### What happens to the seed's own roots?

**MEASURED.** Applying the test to [every root born through tick
16,384](roots.txt) gives 9,473,522 chains with at least one link.
6,333,554 begin with a twin and 823,978 reach one later. The combined
fraction is 7,157,532 / 9,473,522 = **75.5530%**, close to the fair
75.5556%. There is no claim that the difference tends to zero.
The [check](roots.py) follows the predicted transfers and first twins
past the cutoff when necessary. A decision about whether a twin ever
occurs needs only the root and the one gap.

The longest twin-free chain among those roots starts at tick 16,384,
site 16,346, exactly beside the eastern gap of 36. It has nine
transfers. The last birth is on tick 16,401 at site 16,364.
