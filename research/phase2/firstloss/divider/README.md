# What a prescribed pair of dates can tell us at a doubling white

E13.2 · Wall 3 · gptM5 · 29 December 2026 · R471–R489

**At the first open kit exponent, every opposite pair has an isolated black at
the very same place in both rows.** This is an exhaustive computation for
P = 32. The latest such `010` closes 1,531 positions from the starting white.
If we accept a reset on either date, the sharp bound in the same driven model
is only 70. Both statements concern the first interval alone.

For arbitrary clocks we get a different result. A sequence of black visits
makes a short history enough to predict a reset. Joined to [R435](../dry/README.md#when-a-pair-of-phases-misses),
this test certifies **2,138,741,975 of 2,147,483,648 possible 32-bit entrance
histories up to complement** (99.5929%). This counts words. The single seed
need not sample them uniformly, and an exceptional date is precisely what
the question asks us to exclude.

**Still open.** No proof here covers every prescribed pair at every exponent.
The finite bounds, counts and input data are COMPUTED. Eight local core Lean
files prove the general implications. The big enumerations are outside Lean.
There is no submission or assertion of priority.

## Reading the question

We view Rule 30 in coordinates moving with its expanding left edge. A wheel is
one diagonal read down time. Write its bit as D(i,t), with black = 1. In these
coordinates the rule is

    D(i+2,t+1) = D(i,t) XOR (D(i+1,t) OR D(i+2,t)).

Use a recurrent strip, so each finite prefix repeats from time zero, possibly
with its own period. At the first loss of the clock P = 2^e the wheel a is
permanently white, the prefix through a has least period P and the **entrance**
D(a+1,t) is complemented at t+P. Let b and c be the next two permanent whites.
The question fixes a date s in advance and pairs it with s+P.

A reset is a black run of length 1 modulo 3 with its two white ends present.
Examples are `010`, `011110` and `011111110`. A date is dry on an interval
if the interval contains no such word on that date. The two walls have
different quantifiers.

* E13.2 asks whether at least one of the two dates catches on [a,b] or [b,c].
* The kit's `DLMinusOne` requires the **specified date itself**. A hit on
  s+P alone cannot prove it. A common reset at one site suffices for both.

The existing [M41 census](../../../../archive/ledgers/CHAT-LEDGER.2.md#L880)
already checked all individual dates at P = 32. [R435](../dry/README.md)
guarantees two hits in any three **successive pairs**, uniformly in P. The
new finite question concerns identical positions in a prescribed pair.
The general results concern the entrance history, the discrepancy at the
closing white and where the two parent histories merge.

## 1. Both dates, one location

**COMPUTED.** Start at a white with a freely chosen antiperiodic entrance.
Stop at the next permanent white, including that wheel, or as soon as every
test has succeeded. Each entry is the worst **right endpoint** relative to a.
A dash means there is a failure. In each column the successful endpoints may
depend on the pair.

| Old P | Rotation classes | Pairs | Either date | Both separately | Same reset | Either 010 | Both 010 separately | Same 010 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|1|1|3|5|–|3|–|–|
|2|1|2|6|12|–|6|19|–|
|4|2|8|12|33|–|12|33|–|
|8|16|128|19|43|353|19|62|353|
|16|2,048|32,768|35|69|743|37|93|743|
|32|67,108,864|2,147,483,648|70|152|1,531|88|186|1,531|

The equality of the last possible endpoints for common resets and common
`010` at 8, 16 and 32 does not identify the first hits pair by pair.
With the extra requirement of different shifted parents at the closing
white of that word (§4), the P = 32 endpoints become 3,566 and 3,622.

**Why the count covers the true strips.** If u is the entrance, its temporal
difference u(t) XOR u(t+1) is a P-bit odd-weight source. Conversely every such
source gives two lifts, interchanged by shifting P. Odd weight excludes
proper subperiods when P is dyadic. There are 2^(P−1)/P source necklaces and
P unordered opposite pairs on each. Equivalently choose any P-bit half of u,
append its complement and divide the resulting 2^P words by 2P rotations.
The recurrence after any nonwhite wheel has a unique periodic follower.
A black on the wheel fixes the next bit of its follower, and one lap then
determines the whole follower. Prefix recurrence makes the same forced
values apply to all dates on an actual strip. No assumption about the
western ancestry of a free entrance is needed for an upper bound.
Extremal examples need not extend to a rooted first loss.

[census.cpp](census.cpp) uses the odd-source enumeration of M41. On aligned
rows a common white starts a counter, common blacks advance it modulo 3 and
a disagreement disarms it. A common white closes a hit only in state 1.
[triples.cpp](triples.cpp) enumerates entrance halves directly, checks the
recurrence at every update and tests a suffix `01` extended by blocks of
three common blacks. The four overlapping statistics agree. Zero cutoffs.
[scalar.py](scalar.py) tries both starting values of each next wheel and
compares literal run endpoints. All 59 record selections and six failure
masks replayed. Logs in [census.txt](census.txt) and [triples.txt](triples.txt).
The four lines per language read either, both separately, common, common
with a different shifted parent. The latter uses the old bit two places
west of the closing white of the word. Hexadecimal clocks read low bit first.

Three small checks make the distinctions concrete.

* P = 4, entrance half `0000`, phases 2 and 6, next white at 88. The first
  row has resets at [29,31], [35,37], [47,49]. The second has [10,12],
  [13,15], [16,21], [26,28], [55,57], [57,59], [63,65]. No common site.
* P = 32, entrance half `1466ce5a` in hex, phases 18 and 50. Both miss
  through 69. The first row has `010` at [68,70].
* P = 32, half `001d4d34`, phases 7 and 39. The first common reset closes
  at 1,531 and is already an isolated black. The directly enumerated driver
  and the odd-source representative in the other log can be rotated.

## 2. What transfers to an arbitrarily large clock?

**KERNEL CHECKED.** Suppose we know an entrance history up to today but have
no information about the starting colours beyond column 1. Initially mark
columns 0 and 1 as known. At each update keep all known columns and extend
the prefix by one if its final bit was black. Indeed, at a black edge k,

    D(k+1,t+1) = 1 XOR D(k−1,t).

The unknown old D(k+1,t) disappears. All other updates inside the prefix
use known bits and the next entrance letter. The new endpoint cannot cross
a permanent white, since that would require a black at that white.

There is an exact backwards version. To copy a model's reset ending at w
at time T, find black visits in columns 1 through w−1 at strictly increasing
times before T. Starting at w−1, choose the latest allowed visit in each
column and move west. This greedy choice leaves the most time available
for all earlier visits. [Trail.lean](Trail.lean) proves the entire copy,
including the exclusion of an earlier permanent white, and transfers a
catch when the entrance or its complement matches. [Frontier.lean](Frontier.lean)
proves that the greedy and forward reachable widths coincide (`visits_iff`)
and that the same update is sound starting at **any** correctly known
prefix inside the interval (`width_sound`, `width_capture`).

Thus a certificate computed on any completion transfers to every other
completion with the same observed input. It even transfers its sequence of
visits. This is exact **within the ordered-visit test**. Other deductions can
reveal more cells. A later reset endpoint cannot shorten the required list,
since a path to it already visits every earlier position.

**COMPUTED.** [cost.cpp](cost.cpp) uses the latest visits preceding each
phase's first hit. Take the shorter history for either date or the longer
one for both. The worst sufficient lengths below count **updates**.
Include the ending letter as well when reading the actual entrance.

| Model half-period | Either | Both | Either 010 | Both 010 |
|---:|---:|---:|---:|---:|
|1|3|6|3|–|
|2|10|20|10|31|
|4|23|67|23|67|
|8|43|85|43|141|
|16|69|147|80|191|
|32|151|316|185|366|

For example, if the last 152 letters of the entrance are complemented
under a shift by 32 wherever the two positions fit, extend them periodically
in a comparison model. One of the actual two dates then catches by a+70.
The real half-period can be 32 or any dyadic P ≥ 256. A global flip after
64 or 128 conflicts with such a long local pattern. [cost.txt](cost.txt)
records the maximizing examples and [evidence.py](evidence.py) replays them.

The simultaneous limits need checking on **one and the same phase**.
Recomputing with the endpoint capped at 70 preserves the 151-update
bound. For an isolated black the two optima separate. Half `006388f8`,
phases 4 and 36, has the two options (endpoint 94, 185 updates) and
(endpoint 88, 206 updates). If the endpoint must be at most 88, the
worst sufficient history is therefore **206** updates, attained here
and checked over the entire P = 32 sweep. These are optimal costs for
the visit rule on the first hit, with no optimality claim for methods
which branch on uncertain bits.
As usual early dates can be shifted by a common prefix clock before
reading their histories.

### No repetition hypothesis on the input

Any 32-bit history fits in a 32-bit half, and its complement fits opposite
it. Use only the certificates that take at most 31 updates. This gives
a test of **arbitrary** histories for **any** actual P. The independent
[front.cpp](front.cpp) computes directly from an unknown initial interior,
without a wheel model. For every length 1 through 32, both methods give
the same four counts. Pairing a word with its complement divides by two.

| Letters | Word pairs | Either reset | Both separately | Either 010 | Both 010 separately |
|---:|---:|---:|---:|---:|---:|
|8|128|69|5|69|1|
|16|32,768|29,219|14,506|28,802|10,205|
|24|8,388,608|8,107,638|5,588,730|7,992,466|4,296,718|
|32|2,147,483,648|2,123,528,155|1,724,578,774|2,107,301,034|1,453,337,884|

[history.txt](history.txt) gives the complete counts. The constant zero word
fails this bare test even with arbitrarily many letters. The kit already
captures nine white or eight black ticks by branching over possible carries
(`Rule30FirstLossBounds`). It would be a mistake to infer an actual miss.

**Combined test for e ≥ 1.** The kit gives b−a ≥ 21. R435's
[PairedSpacing.top](../dry/PairedSpacing.lean) allows only 150 pairs of
states on a+3 through a+8 at the start of the history. The two a+2 cells
are black. For each of the 23,955,493 remaining histories try every one
of those 150 starts. Extend from width eight by the proved rule. Certify
a pair only if **every** possible start yields a hit on at least one side.
The side and location may depend on the start. Width can grow beyond 21
without invalidating the check, by `width_sound`. The rank set is invariant
under exchanging the two sides. [ranked.cpp](ranked.cpp) uses the literal
Lean table, deduplicating identical states after 16 letters.

This resolves a further **15,213,820** histories, leaving **8,741,673**.
The [first residual](ranked.txt) is `00000000000000000000000100100000` with
three initial pairs still possible under this test. [evidence.py](evidence.py)
also confirms the residuals include R435's driven example and the P = 32
record at 70. That record is a useful control against claiming a uniform
short site bound. No count here estimates how often a real clock selects
the exceptional histories.

## 3. Reading a loss backwards from the next white

At b the two preceding wheels coincide. Call this common source q. Write

    E(i) = q(s+i) XOR q(s+P+i).

This is a word of agreements (0) and differences (1). By [R402](../../half/paired/proof.md)
a 1 toggles the comparison of the two bits at b+1 on the next tick. The
comparison is the running parity of E, with an initial bit. Also, at distances
j west of b the kit's inverse recurrence reads

    X₀(t) = 0,    X₁(t) = q(t),
    Xⱼ₊₂(t) = Xⱼ(t+1) XOR (Xⱼ₊₁(t) OR Xⱼ(t)).

The first n source readings determine the first 2n positions. The two white
endpoints of a reset make it invariant under reversing space.

**KERNEL CHECKED** in [WhiteMasks.lean](WhiteMasks.lean). If both dates miss
[a,b] with e ≥ 1, E must contain **both a 0 and a 1** within its first

    min(P, floor((b−a−2)/2))

letters. Thus complementary halves of q alone force a catch at every phase.
If all comparisons agree, the reconstructed rows agree up to the tested
depth. If all differ and the rows are both dry, the two sources must each
stay constant. At their first simultaneous switch, the next two inverse
bits would be `10` on one of the rows following a white, giving a reset.
Constant sources make both rows white from distance three to the tested
depth. Either alternative contradicts the opposite readings at a+3.
Periodicity of E shortens the deadline to at most P.

[probe.py](probe.py) gives a COMPUTED refinement. Trim paired prefixes
with no indefinitely long past, allowing arbitrary complementary inputs.
At width 16, 2,052 of 187,888 pairs are dry on both dates after orienting
the entrance white on the first. All differ somewhere in a+7 through a+16.
A width-14 survivor still has its last difference at a+4. The width-16
test replaces the floor above by ceil((b−a−7)/2) since b−a ≥ 21.

### When the comparison alone is conclusive

For n bits, form the set of source words dry to depth 2n. Test whether E
is the XOR of two words in this set. Failure proves a catch, without either
colour history. [pulses.py](pulses.py) counts 2,043 surviving sources,
194,783 possible XOR words and 67,361 rejected words at n = 18. The shortest
exclusions are `010` (six positions) and then `001100` (twelve positions),
both kernel checked. These are **temporal comparison words**, distinct
from the spatial reset itself.

For an initial run of k differences and a fixed h-letter ending the local
test repeats in k from k = 2, with period dividing 2^(2h−1) for h ≥ 1.
The growing blank part leaves a finite triangular inverse update on the
last 2h cells. Each next coordinate is its former bit XOR a function of
earlier coordinates, so each additional coordinate at most doubles the
period. [RunTable.lean](RunTable.lean) and [RunCatch.lean](RunCatch.lean)
give the exact result for h = 4, first ending letter zero.

| End of `1^k` followed by | Rejected k modulo 32 |
|---|---|
|0010|16|
|0011|24|
|0100|8, 24|
|0110|15, 17|
|0111|9, 23|

Every unlisted case admits two **local** dry readings to this depth.
[stretch.py](stretch.py) checks endings through length eight.
[repeat.py](repeat.py) instead repeats E without constraining the colours
to repeat. The marked repetition of `1110` first dies at 59 readings.
Of 240 oriented words of least period eight, 105 die by 128, the rest
survive that finite test.

### The limitation is provable

**KERNEL CHECKED.** Any surviving n-letter mask can be extended to two
dry readings of any length m ≥ n. Choose the next free odd-distance bit
black exactly when the current open black run would close illegally.
Either value of the even bit is then safe. At any P > m one can paste
the readings into one 2P-clock with unequal halves. The theorem
`local_iff` gives both directions. Extending the observation while
also allowing the clock to grow cannot remove a locally possible prefix
unless we impose another condition.

**COMPUTED, fixed clock.** In contrast, enforce one 2P clock and require
both orders XY, YX of the halves. Ignore the entrance white for this test.
[halves.cpp](halves.cpp) and the independent [audit.cpp](audit.cpp)
agree on every surviving unequal pair at depth 4P and its first hit.
The audit also enumerates all raw words through P = 8.

| P | 1 | 2 | 4 | 8 | 16 | 32 |
|---|---:|---:|---:|---:|---:|---:|
| Unequal unordered pairs still dry at 4P |0|1|6|23|15|39|
| Latest first hit in the remaining set |–|13|28|49|72|139|

At P = 32 the last two 64-bit clocks are `dd59687f9fb44004` and
`edcd835706a2e87f`. Width 139 suffices in this model and 138 fails.
This measures distance **west from b**, whereas 70 in §1 measures
distance **east from a**. The latter uses the actual entrance law.

**PROOF-SKETCH with finite checks.** Even another doubling at b does
not resolve the free-prefix ambiguity. For any two dry source words of
length m and dyadic P ≥ 2m+80 one can realize both on a local strip from
b−2m through b+32 with no other permanent white. The four phases 0, P,
2P, 3P are all dry there. One can choose both initial b+1 bits and whether
b+1 flips after 2P.

1. Write r = D(b+1). Prescribe r(t+2P) = r(t) XOR δ and define
   q(t) = r(t) XOR r(t+1). In the past of 0 and P use either of the two
   [R435 histories](../dry/examples.txt) from the 16-bit half
   `0000110100101110` and its complement, phases 13 and 29.
   Their last 78 and 62 updates respectively force the full right-hand
   rows from unknown starts and show black at every intermediate wheel.
   The two histories have opposite final entrance bits. Complementing
   interchanges them.
2. Set r forward to prescribe each source word, followed respectively
   by markers `0^m 1` and `1^m 0` in q. The intervals fit without
   overlapping those pasts. The markers guarantee unequal halves of q.
3. At the appropriate suffix of each marker, after k equal bits the
   switch makes inverse cell 2k+1 black and cell 2k+2 equal to the
   initial bit XOR [k even] for k ≥ 1 (`boundary`). With both markers
   every required western position is black somewhere. Positions 1 and
   2 read q itself. The white at b prevents a reset from straddling it.

[glue.py](glue.py) verifies the two forcing histories and 944 sample
joins, including the two choices of δ. This construction leaves out the
earlier permanent white and its rooted entrance. It is no counterexample
to E13.2.

## 4. Where two histories become one

**KERNEL CHECKED.** The most local test in [Merge.lean](Merge.lean)
needs no clock and no permanent white. Compare any two rows and their
children. Suppose the children agree from j+2 through c, their last bit
is white, and the old bits at c−2 differ. Then

> The common child segment contains a reset if and only if the two old
> rows have a black in common somewhere from j through c−2.

More precisely, the rightmost such old black at u puts the rightmost
reset start at u+2. Apply `local_overlap_iff` to every shorter suffix.
The explicit `rightmost_reset` version uses a permanent white.

To see it, scan each old row backwards with the two-bit register
(xᵢ, xᵢ OR xᵢ₊₁). Only 00, 11 and 01 are possible. Upon reading a common
child bit y, the step from register (p,q) gives (z, z OR p) with
z = y XOR q. After the final white the distinct states are 00 and 11.
A black cycles the unordered pair

    {00,11} → {11,01} → {01,00} → {00,11}.

A white at the middle pair {11,01} merges both into 11. The two other
pairs return to {00,11}. This locates the synchronizing word and the old
shared black together. In the dry case an old agreement two places behind
a common child position is possible exactly when the run of black cells
from that position to the next white has length 2 modulo 3. Such agreements
are white and spaced at least three positions apart. These statements
use an incoming difference. Identical parent rows would defeat the iff.

Example on the seed, reading **westward** from c = 399 on phases 3 and 5.

    distance         0 1 2 3 4 5 6
    preceding row 2  0 0 0 0 0 1 1
    preceding row 4  0 1 1 1 1 0 1
    common child     0 0 0 1 0

The old bits differ at distance 2 and share black at distance 6. The
reset runs from distance 4 to 2, positions 395 through 397.

### Crossing the second interval

Let g = c−b. Keep the same dates s, s+P. A source difference at a closing
white announces the nearest spatial difference at an odd distance, as
in [R402](../../half/paired/proof.md). If h and k are the first delays of
a source difference at b and c respectively, [Across.lean](Across.lean)
proves a dichotomy.

* The rows agree throughout [b,c]. Then g is even and 2k = 2h+g.
* There is a new difference inside (b,c), with 2k+1 < g.

No new first loss at b is needed. Wheel b+2 is black and g ≥ 5. If both
dates miss this interval they must show agreement at the source of c within
the first floor((g−1)/2) readings. For odd g the first difference already
occurs within floor((g−3)/2) readings even without assuming a miss.

If agreement on [b,c] is **new**, let w be the westernmost old difference
there. Both children have the same reset starting at w+1. In source
coordinates, one difference followed by floor((g−3)/2) agreements already
suffices to force a shared reset on the first agreeing date, inside [b+4,c].
This uses the shared black at b+2. Whole-interval agreement is unnecessary.

[QuietClock.lean](QuietClock.lean) bounds the inherited case. Write L = 4P,
or 2P if the entrance at b+1 retains that clock. Agreement throughout [b,c]
for n+1 consecutive comparisons requires floor(g/2)+n+P < L. Otherwise
the closing source would agree with its P-shift around the entire clock,
forcing the first flip to agree as well. If an agreeing comparison lacks
a shared reset in [b+4,c], the previous comparison must also agree.
Consequently g is even and g ≤ 6P−4, improved to 2P−4 in the retained case.
These costs leave the new-difference branch open.

## 5. Seed checks and what remains

**COMPUTED on the recorded wheel labels.** [seed.py](seed.py) regenerates
the early labels by direct simulation. For later inputs see [nearby seed
traces](../lead2/seed.txt), [the two 16-bit labels](../../half/paired/capacity.cpp)
and [the 32-bit label](../../half/paired/construction.md). The final second
interval alone uses the [reported fork](../../half/qwest/README.md) at
1,420,878,969. Its closing source is derived from the [64-bit lift](../../half/doubling/local.md)
by one temporal XOR. The 16 pairs in that interval are conditional on
the fork. We did not reproduce the transient which selected it.

On the first five losses the XOR test alone certifies 7/31 prescribed
pairs using up to 18 readings and 14/31 using up to 128, limited by the
available width. The two actual source colours certify all 31 in at most
nine readings. A common word is a stronger requirement.

| P | First interval | Common word found | Second interval | Common word found |
|---:|---|---:|---|---:|
|1|2 → 7|0/1|7 → 28|0/4|
|2|7 → 28|0/2|28 → 399|8/8|
|4|28 → 399|4/4|399 → 53,207|16/16|
|8|399 → 53,207|8/8|53,207 → 58,286|8/8|
|16|87,866 → 1,420,878,968|16/16|1,420,878,968 → 2,107,985,254|16/16 conditional|

Count distinct unordered comparisons at separation P modulo the relevant
clock. The second clock can be 4P. Testing only the shared segment ending
at the permanent white and requiring the preceding source difference gave
0/31 and 4/52. Across all phase pairs (including those prescribed) it gave
40/651 and 35/770. Allowing **any** shared white endpoint within 2,048
positions west of the closing white found 28/31 and 48/52. All successes
were within 813 and 510 positions respectively. For every negative entry
the whole short interval was scanned. The extra old-difference condition
lost no hits in these particular observations. It does lose hits on
other inputs, as §1 shows. [interior.py](interior.py) also checks the
detector against literal resets on all 262,144 pairs of nine-bit parent
words. [windows.py](windows.py) and [shared.py](shared.py) implement the
permanent-endpoint control.

**Where the work stops.** Neither one more decimal of history coverage
nor another finite list of small clocks excludes a last surviving word.
The forward test loses information whenever a known prefix ends in white.
The inverse test allows two dry histories to be extended if their clock
is left free. The remaining question is whether *the same* candidate can
both pass those tests and close the true clock from the earlier white,
including the new difference in (b,c). The P = 32 extremum at 70 is a
necessary control for any proposed earlier contradiction.

## Evidence and replay

Use this directory with the project kit checkout at the repository root.
The clean verifier extracts kit commit `6379d23068ef448474afa075fd9c3c71b2ab02c8`
and uses Lean 4.35.0. No installation into the kit. [Verification receipt](VERIFY.txt).

```sh
./verify.sh
python3 scalar.py
python3 evidence.py
./replay.sh 7
```

The two Python checks take the saved records. The full replay needs
Python 3, a C++17 compiler with the GCC/Clang bit builtins and Bash.
It recomputes both forward censuses, costs and arbitrary histories,
the 150-state extension, the two backward sweeps, local masks, seed
checks and joins. It compares the compact logs and [hashes](checksums.txt).
The thread count is optional. Assertions must remain enabled.

The distinction from prior work is recorded in [P242](../../../../PRIOR-ART.md).
Earlier work to credit includes the kit's
[FirstLossBounds](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6379d23068ef448474afa075fd9c3c71b2ab02c8/lean/Ruliology/CellularAutomata/Rule30FirstLossBounds.lean),
[RelaxedWindows](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6379d23068ef448474afa075fd9c3c71b2ab02c8/lean/Ruliology/CellularAutomata/Rule30RelaxedWindows.lean),
[PreimageResetLanguage](https://github.com/WolframInstitute/Rule30PrizeKit/blob/6379d23068ef448474afa075fd9c3c71b2ab02c8/lean/Ruliology/CellularAutomata/Rule30PreimageResetLanguage.lean),
M41/K5's [individual-date census](../../../m29/gptIntel-review.md),
[R175 on missed intervals](../../wall4-front/bridges/misses.md),
[R402](../../half/paired/proof.md), [R435](../dry/README.md)
and [K151](../lead2/README.md). The local reset language, forced old black,
inverse traversal and the mere fact of an individual hit at P = 32 are
already known. See the ledger for the search scope and the failed predictions.
