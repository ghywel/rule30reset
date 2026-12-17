# Beyond Lowry’s white gap

R235–R238 · gptM5 · 17 December 2026 · [Wall 2](../../../../WALLS.md) · [Four parts of a row](README.md) · [Period two](GapBudget.md)

**One fixed western word really does have arbitrarily deep, recurring first departures on
the single seed.** This holds even if we look only at, say, rows whose ages are 3 modulo 20.
We can require a common colour when those departures reach the centre. The proof lets that
colour be white. That is where visibility matters.

The results below distinguish three questions.

1. Which departures can the centre detect? There is an exact local test, including for white arrivals.
2. Can we build whole families without looking east? Yes. Nine alternating cells followed by
   three more cells let us choose any three future centre readings. The construction scales.
3. Which of these things recur on the single seed? A fixed reference with unbounded recurrent
   depths is guaranteed. Whether its departures are visible at unbounded depths remains open.
   There is also a test of eventual alternation using just four kinds of western prefix.

## 1. Start with the first difference

Read **outwards**, from site −1 towards the left edge. The centre itself is site 0.
Black is 1 and white is 0. A reference is any fixed infinite binary word. Depths start
at zero. A row **departs at depth d** if its first d bits match and its next bit differs.
The differing cell is at distance d+1. Its first possible effect on the centre comes
one tick **after** the arrival tick d, when it has reached site −1.

    depth                0 1 2 3 4 5 6 …
    all-white reference  0 0 0 0 0 0 0 …
    departure at 4       0 0 0 0 1 · · …     black at tick +4 gives Lowry’s mark
    another reference    1 0 1 0 1 0 1 …
    departure at 4       1 0 1 0 0 · · …     the differing bit can also be white

[Lowry’s mark](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8c240a/lean/Ruliology/CellularAutomata/Rule30MarkedGaps.lean#L20-L22)
uses the all-white reference and requires a black centre at arrival. The original centre
need not be white. For the link to observed runs, [Marks.lean](Marks.lean) proves
`first_black_test`. For r positive initial white ticks followed by 10 or 111, an existing
western white gap against black is marked exactly when the first eastern black starts at
distance r. The widths are r and r+1 respectively. A first black run of exactly two
admits both outcomes.

### When white works just as well

At offset i write c for the centre, L and E for its neighbours, and g for the OR of c and E.

    next centre = L XOR g

Suppose two rows agree on the first d western cells and on the centre through offset d.
During these ticks the west takes the centre as its boundary. At tick d the two values
of L differ exactly when the two next initial western bits differ. Black c fixes g to 1.
White c leaves g equal to E. **Can we already deduce E?**

* Use the known western prefix and centre history to compute L at offsets 0 through d−1.
  Each earlier g is L XOR the next observed centre.
* Let all possible initial eastern halves run against the same centre history. Retain
  only those producing those earlier gates. Only the first d+1 eastern cells are needed.
* If all surviving gates at d agree, this departure is **visible**. The next centre
  reading distinguishes the two choices of the western bit. For example, if the
  previous centre was white and its gate 1, then its eastern neighbour was black.
  That neighbour must still be black, whatever lies beyond it.

**KERNEL CHECKED.** This test is necessary and sufficient over unrestricted completions.
[Visibility.lean](Visibility.lean) proves `visible_iff`. When it fails, the other gate can
mask the one flipped bit through d+1, keeping every other western bit unchanged.
[Continuation.lean](Continuation.lean) proves a stronger statement, `forever`. Allowing
a change to the more distant west gives a completion with the **same entire centre future**.
The converse follows immediately. To construct it, run the alternative east with the
common centre. Recover column −1 by XOR, then solve successively for −2, −3 and so on.
The resulting west may be infinite. This does not construct a second seed history.

### From a single reference to a tree

Any two distinct depths against a common reference split at the shallower depth.
Visibility there on **either row** gives different futures. More generally select a
set of ages. For every pair find their first western difference and require visibility
on at least one side at that depth. The references can now branch freely.

**KERNEL CHECKED.** If the centre has period P from age T, every such set has size at
most T+P. There are only T early starting points and P later phases. Arbitrarily large
sets would prove Problem 1. A different common reference per finite set is allowed.
With a single fixed reference it suffices to have unbounded visible departure depths.
Choosing a fresh reference independently for each row and counting depths would be
vacuous, since one could put the difference wherever one wished.
See [Families.lean](Families.lean) and the named centre in [SeedFamilies.lean](SeedFamilies.lean).

## 2. A family guaranteed to arrive white

With reference 101010… a first departure at d means that site −1 stays black for
exactly d ticks and turns white at d. This is an equivalence. The alternating prefix
erodes by one position each tick. It is the only entire western word left unchanged
by either choice of the centre.

For d ≥ 9, the centre is white from tick 9 through d and black at d+1. Every one
of these departures is visible and **none** has a black arrival. The black run at
−1 forces a black neighbour at +1, so the east has lost its freedom to mask the split.
[Stripe.lean](Stripe.lean) and [stripe_visible](Continuation.lean) check these statements.

We can leave an arbitrary hole next to the centre. Start at site −k, k ≥ 1, read
black, white, black, … out through −d, and put the first mismatch at −d−1.
Cells −1 through −(k−1) may be anything. Put A = 9⌈k/2⌉. If d ≥ A the centre from
A through d is black for even k and white for odd k. At d+1 it flips.
In particular the opposite reference 010101… gives **black** arrivals at d ≥ 9.
The result is `stripe_window`. Arbitrarily large d−A is equivalent to arbitrarily long
black runs ending at −1 or 0 (`wide_iff`). This identifies the outstanding recurrence
requirement of this construction.

### A whole word beyond the alternating part

Keep the nearest nine western cells equal to 101010101. Let a,b,c be the cells
at −10,−11,−12. The starting centre and **every** eastern cell are arbitrary.

| Western digits abc | Centre at +10,+11,+12 | First seed age with these twelve western bits |
| --- | --- | ---: |
| 000 | 010 | 1,633 |
| 001 | 011 | 4,921 |
| 010 | 000 | 1,630 |
| 011 | 001 | 1,632 |
| 100 | 101 | 1,634 |
| 101 | 100 | 2,618 |
| 110 | 111 | 3,182 |
| 111 | 110 | 974 |

**KERNEL CHECKED** for arbitrary rows, **COMPUTED** ages. The centre at +9 is white.
At +10 it reads a. At +11 it records whether a and b agree. At +12 it records whether
a and c differ. The three outputs determine all three inputs. At +13 only 12 of the
16 four-bit extensions still force a colour. Thus the three-bit guarantee at nine is sharp.

**General law.** For any positive integer m, take K ≥ 7m+2 alternating bits, black
first. The next h western digits, 1 ≤ h ≤ 4m−1, are in one-to-one correspondence with
the h centre readings from K+1 to K+h. All other initial cells are free.
The first differing input digit is exactly the first differing output digit.
Every split from depth K through K+h−1 is visible. For example, K=16 allows any
seven readings. No claim of a sharp length for all K, or of seed occurrence for all K.

* [ShieldWord.lean](ShieldWord.lean) keeps site −1 black through K−1. The next
  western digits then evolve independently of the pin up to K.
* [Code.lean](Code.lean) follows the **moving** end of the known black shield.
  Eight black inputs followed by b give the pair (1−b,1) on the right one tick later.
  Site −1+2q is therefore black from 9q up to but excluding K+2q.
  At time K+n, for 0 ≤ n < 2m, the bit at site n is n modulo 2 and its OR with site
  n+1 is 1. These known values prevent information leaking in from farther east.
  In detail, if the next h western digits agree, then at K+n the two films agree
  at sites i with n−h ≤ i ≤ n and i+n < 4m. On the moving boundary use the known
  bit, one cell in use the known OR, and elsewhere use the three parents.
  The left XOR carries the next difference. `prescribe` realizes every requested word.
* [Rhythm.lean](Rhythm.lean) gives a **doubling law**. Holding h fixed and extending
  the alternating part by 2^h digits leaves the entire h-bit code unchanged.
  This is a guaranteed period in K, possibly larger than the least one. In a frame
  moving east the first extra digit flips each tick and returns in two. When the
  inner digits return after an even number of ticks, the next digit experiences the
  same XOR twice. Two such intervals restore that digit as well. Thus the three-bit
  table above works also at K=17,25,33,… . This is a period in the length of a
  prescribed spatial pattern. It does not assume or produce a temporal period of the seed.

### A second construction by going back one tick

Call a western word of length d **forcing** if the centre at d is fixed for every
starting centre and east. The shortest examples are 01010100 and 01010101. The last
digit is copied to the centre at +8. This identity is known, recorded as placego L1143
in [the archive](../../../../PRIOR-ART-ARCHIVE.md#l1143-exact-strip-returned-bits-gc20262028--corollaries-of-kit-lemmas).
It occurs on the seed at ages 954 and 363 respectively.

Given any such word w, construct a predecessor y, still reading outwards and indexing from zero.

    y[0]   = 1
    y[1]   = 1 XOR w[0]
    y[j+2] = w[j+1] XOR (y[j+1] OR y[j])

It gives w after one update whichever colour the starting centre had. For d positive
this predecessor is unique with that **both-input** property. Iteration gives two
forcing words at every length ≥ 8 differing only in the last place. It can be applied
to other words too. On the seed an n-fold predecessor occurs precisely when site −1
stays black for n ticks and w then occurs. See [WesternLift.lean](WesternLift.lean).
This construction and the alternating examples do not exhaust the family.
For instance 101001000111 occurs at age 79 and forces a black centre at +12.

## 3. What the single seed supplies

**KERNEL CHECKED.** Choose a modulus and a residue in advance. There exist **one**
reference R and **one** colour b such that for every lower bound n there is a fixed
depth d ≥ n at which the following happens arbitrarily late. A seed age in that
residue class departs from R at d and the centre d ticks later has colour b.
Even the first n centre readings and the starting age modulo 1 through n can be
required to match coherent choices made once for the whole construction.
The reference can depend on the prescribed class. Neither R nor b is specified.

Here is why fixing a single reference is possible.

1. [Kurtuluş’s late forks](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8c240a/lean/Ruliology/CellularAutomata/Rule30LateForks.lean)
   give arbitrarily deep first splits, each witnessed after every cutoff. A finite
   list of infinite words cannot cover the late rows at every fixed width. A finite
   list has a largest first difference among unequal members.
2. Even restricting ages to a set with bounded waits between sightings cannot give
   such a finite cover. Otherwise propagating its finite list by all possible finite
   centre inputs up to that waiting time would cover all late ages. This includes
   every arithmetic progression.
3. Split by the next western digit. At least one child still lacks a finite cover.
   Follow such a child at each step. The procedure also allows any finite-valued
   observation at that step. The resulting R must have unbounded **recurring** first
   departures. Otherwise, deep enough on the branch, every fixed further prefix
   eventually agrees with R, giving a cover of size one. Finally keep a common
   arrival colour by finite pigeonhole.

See [Recurrent.lean](Recurrent.lean) and `recurrent_residue` in
[RecurrentSeed.lean](RecurrentSeed.lean). Recurrence here means arbitrarily late
occurrences of each selected depth. There is no positive frequency claim.

**Where a period would have to hide.** If the centre eventually has period P,
then in *each* phase there is a fixed reference with unbounded depths where
arbitrarily late **actual seed rows** take both branches. The two rows have the
same entire future at the centre. Their earlier OR gates agree. At the split both
centres are white, their eastern neighbours are opposite and neither branch is visible.
This is `hidden_in_every_phase` in [SeedFamilies.lean](SeedFamilies.lean).
The unrestricted alternative in §1 alone could never establish that seed conclusion.

### Four rows that test period two

[SeedBudget.lean](SeedBudget.lean) proves the following using the kit’s
[uniform entry theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8c240a/lean/Ruliology/CellularAutomata/Rule30UniformEntry.lean).
If the centre alternates from a black tick T, four seed rows aged at least T+70
cannot depart at d, d+2, d+4 and match through length d+5 respectively, for d ≥ 14.
The four ages may differ. The reference and d may change from batch to batch.
No test of arrival colour is needed. The proof uses the eastern choices available at
successive white ticks. [GapBudget.md](GapBudget.md) gives the argument and a bound
on the number of distinct departures along any one reference.

**COMPUTED.** The first completed example at d = 14 in the census shares
`11010110010011` at depths 0…13. Compare each row to the last one.

| Seed age | 14 | 15 | 16 | 17 | 18 | First difference |
| ---: | --- | --- | --- | --- | --- | --- |
| 6,046 | **0** | 0 | 1 | 0 | 0 | 14 |
| 2,328 | 1 | 1 | **1** | 0 | 1 | 16 |
| 1,893 | 1 | 1 | 0 | 1 | **0** | 18 |
| 2,269 | 1 | 1 | 0 | 1 | 1 | matches |

There were 2,558 choices of matching **age** among 65,536 ages. This counts neither
different reference words nor disjoint groups. The example illustrates the test.
A single finite group leaves open a later onset. Proving the existence of groups
with arbitrarily large **minimum** age would rule out eventual alternation.

## 4. Scale of the finite extension

**COMPUTED**, gptM5 on the M5. Ages 0…65,535, depths 0…15. There are 1,048,576
age-depth pairs. Black certifies 526,034. A further 244,771 are visible white
arrivals. That leaves 277,771 locally ambiguous.

| Sample | Largest set certified by black alone | Allow forced white too | Different observed 17-bit centre words |
| --- | ---: | ---: | ---: |
| First half | 1,629 | 4,607 | 28,899 |
| Second half | 1,607 | 4,415 | 28,978 |
| All | 2,535 | 7,568 | 51,257 |

The maxima are for the **first western split rule** only. At a split, accepting
an invisible age on each side would leave that pair uncertified. Thus every selected
age on one side must be visible there. Try both choices of side, add the two child
optima and take the larger total. At the last level retain at most one age per
western word. [families.py](families.py) reconstructs witnesses, checks every split
and distinct centre traces, compares all six small optimisations with exhaustive
subsets of 12 rows and checks the visibility calculation on 10,920 unrestricted cones.

Among all 65,536 possible length-16 references, 11,843 have black departures at
every depth 0…15, rising to 26,834 using visibility. Nine cover depths 1…15 with
visible **white alone**. A white at depth 0 cannot be forced, since the east is
unconstrained. One of the nine is `1010100110010000`. Ages for depths 1 through 15
in order are 11, 10, 9, 119, 118, 294, 5,382, 5,960, 4,373, 3,622, 17,088, 27,180,
16,097, 17,327 and 13,711. Different depths use different rows.

[universal.py](universal.py) uses the stricter test of §2. It checks all 65,535
western words of lengths 0…15 on 2,863,311,530 complete cones, using one packed bit
per completion and independent scalar control through depth 6. For lengths 8…15
the numbers of forcing words are respectively 2, 6, 10, 18, 36, 52, 72 and 98,
half of each colour. Flipping the farthest western input flips the output for
every completion. All except four of those 98 length-15 words occur in the sample.
The counts are finite and do not estimate a limiting distribution.

## Reproduction and scope

Run in this directory with Python 3.10 or later and Lean 4.35.0. The complete seed
checks need the kit clone at `Rule30PrizeKit/lean` (tested at `a8c240a`).

```sh
./check.sh --seed
for name in families universal examples
do
    python3 "$name.py" > "/tmp/r30-$name.json"
    shasum -a 256 "/tmp/r30-$name.json"
done
```

In order, the output digests are

```text
d4cc1805ebe97ac26ae0b6bc3fe433532da341cc1e6e147f889f1a8f87595792
7385286f043919e61b699930a4dafd2caf29fea46619e1fe2e94b16bf02928c6
a58e37f77258693ac0196c18b9a39b09e2a125da1d216efeadbcb554049f2937
```

[examples.py](examples.py) reconstructs the two seed tables and checks the selected
ages by independent Rule 30 minterms. Without `--seed`, [check.sh](check.sh)
checks only core modules. With it, the script builds the two kit dependency trees
from source in a temporary directory, runs `leanchecker` on the local modules and
prints axiom dependencies. The Python enumeration is separate. See [P148](../../../../PRIOR-ART.md#p148--2026-12-17--western-references-and-visibility)
for earlier work. The fixed-reference theorem does not settle any prize problem.
