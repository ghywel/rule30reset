# How far away can a countdown matter?

**PROOF-SKETCH. Hand proof for all finite parents.** To get the exact black countdown
at site j after h ≥ 1 ticks, the smallest fixed input window of labelled
sites is

    j−4h through j+h, inclusive.

A black signal in the ordinary binary row can travel only one site per
tick. A change in the **date that a black site will turn white** can travel
four. At that speed each tick adds three to both countdowns, preserving
the difference. It is possible to sustain this for any chosen finite
number of ticks on suitable finite parents. This does not establish
arbitrarily long occurrences in the single seed.

There is a large saving when only a short forecast is needed. For
example, to tell whether the site will be black at ticks 100 through
105, it suffices to ask for a countdown capped at five at tick 100.
The required western reach drops from 400 to 105.

## Exact results

Write A for the extra black ticks remaining, with −1 for white.
A cap K means replacing A by min(A,K), so K = 0 records just colour.
Use either full input labels or labels capped at any L ≥ K. For full
output use full input. The [last section](#extension-to-a-less-informative-input)
covers L < K. An input set is sufficient if its labels determine
the desired output for every white-padded finite binary row. This concerns
valid labels assigned by [the alternating stretch rule](../rain/clocks.md).

The eastern reach is always h. The least western reach R is

| Output | R |
|---|---:|
| 0 ≤ K < 3h | h+K |
| K = 3h | 4h−1 |
| K > 3h or full countdown | 4h |

The table gives more than a radius bound.

* For R < 4h every sufficient set must contain the entire interval
  from j−R through j+h, with one exception. At h = 2, K = 0, **site j
  can be omitted** if the input cap is at least two or the input is full.
* For R = 4h put p = j−4h. Every sufficient set must contain all sites
  from p+1 through j+h. To omit p at K = 3h+1, include p−1. To omit p
  at larger caps or for the full countdown, include both p−1 and p−2. Thus the
  interval of 5h+1 labels is smallest by cardinality and is uniquely
  so except at this cap.

These claims concern fixed input sets, with arbitrary computation on
them. Adaptive reads have a sharper guarantee at the end of this note.

## Upper bounds and the last unit of saturation

The [one-step rule](../rain/clocks.md) uses four sites west and one
east. It also works with equal finite input and output caps by
[the local analysis](local.md). In particular a saturated black site
can check whether it will stay saturated. If the first neighbour west
is white and the next black, the countdown is two plus that second
neighbour's countdown. Otherwise a black site has countdown zero or
one. This suffices to decrement at any positive cap. At cap zero use
ordinary Rule 30. Iteration now gives the 4h bound.

For a finite output cap K one can instead build the ordinary binary
sites j−K,…,j at tick h. The westernmost input used is j−K−h. Counting
changes of colour westwards from a black j stops on the first equal
pair or at K, giving the h+K bound.

The only route from p = j−4h in h ticks uses a jump of four on **every**
step. On the first step the value at p can affect p+4 only if the
parent at p through p+5 is

    1 1 0 0 0 1.

Indeed, by the eastern birth rule, p+1 must be black with countdown
zero. That already forces p black. A positive countdown at p+1 would
give the new western twin countdown zero independently of p. In the
displayed case the western twin at p+2 and the eastern one at p+4 have

    A'(p+2) = A(p)+1,          A'(p+4) = A(p)+3.

Clip the answers if appropriate. Hence if two inputs agree from p+1
through j+h, any difference reaching j must have followed h such jumps,
starting with two black values and adding 3h to both. At K = 3h both
outputs would be saturated. This proves the one-site saving.

For the alternative input set omitting p, the same first-step test
suffices. In its only sensitive case p is known black. A black p−1
gives A(p) = 0. Two whites west give A(p) = 1. Otherwise A(p) =
A(p−2)+2. The same rule capped at K recovers the needed label.
At K = 3h+1 the final answer on a full-speed route distinguishes
only zero from positive at p, so p−1 alone does the job.

## The extreme western input

We use the established four-site advance of the checkerboard front.
The [finite construction](../rain/chains.md#counting-the-twins-required-for-a-wide-stripe)
gives a word beginning `110001` at p that supplies the same six-bit
pattern four places east on the next tick, then again, for as many
steps as requested. See also [K138–139 and the credits for the lock](../../alternating-suffix/README.md#3-the-lock-costs-exactly-one-bit-per-cell-of-width-exact).
The construction only prescribes the row from p eastwards. Indeed each
next six-bit test uses sites strictly east of the preceding p in its
parent row. Change the whole west freely.

For h = 2 use `11000111100` starting at p = 0. In each example the
initial labels at every positive site agree, since the first two
black cells stop the alternating scan.

| Black sites west of 0 | A(0) | A at site 4 after one tick | A at site 8 after two ticks |
|---|---:|---:|---:|
| −1 only | 0 | 3 | 6 |
| None | 1 | 4 | 7 |
| −2 only | 3 | 6 | 9 |

For any h the last column becomes A(0)+3h at site 4h. Comparing
the first and second rows proves the radius claim at K > 3h and
shows that a set omitting p must include p−1. Comparing the second and third
rows forces p−2 when p is absent and K ≥ 3h+2 or the output is full.

## Every intervening western label matters

Translate coordinates to put the input being tested at 0 and the
output at D. First suppose h < D < 4h. There are two finite inputs
whose labels agree **everywhere except at 0**, yet whose exact output
countdowns are

    D−h−1    and    D−h.

Thus this input is essential as soon as the output cap reaches D−h.

Choose c = 2 for even D and c = 3 for odd D. Arrange an eastern
birth at c after one tick. Use whites up to and including c, with
just site 0 free to flip. Put a black at c+1. For c = 2 the eastern
birth has countdown one or zero according as site 0 is white or
black. For c = 3 it has one or two, since a black at 0 makes a
western twin of countdown zero. The first two sites east of 0 are
white in both inputs, so **no other initial label changes**.

Make the new row from c eastwards begin a sequence of four-site
advances. This is possible by one extra backward step of the
[finite construction](../rain/chains.md#counting-the-twins-required-for-a-wide-stripe).
The lifted parent beginning at c−4 starts with `110001`. Retain
only its portion from c+1 on. Its bit at c+1 is black. Replacing
the portion through c as above preserves the whole prescribed
child from c on, because c−1 and c are both white.

Advance by fours, taking just the western twin two sites ahead on
the last step if needed. This reaches D on tick

    q = 1 + ceil((D−c)/4) ≤ h.

Each jump of length r adds r−1 to the countdown. The two values at
tick q are therefore D−q−1 and D−q. They both survive through tick h
since D > h. Subtracting h−q gives the claimed pair.

## Every site in the ordinary binary cone

Now −h ≤ D ≤ h. Again toggle only site 0 and leave sites 1 and 2
white so all other input labels agree. With one exception we can
make the two **colours** differ at the target. All unspecified sites
in the following constructions are white. A common remote eastern
black can be added if both parents must be nonempty.

Put m = D+h and write yᵢ(t) for the bit at physical site i−t at
tick t. Then

    yᵢ(t+1) = yᵢ₋₂(t) XOR (yᵢ₋₁(t) OR yᵢ(t)).

The target is yₘ(h). Toggling a second bit at m changes yₘ(h)
exactly when yₘ₋₁(t) is white at every tick 0,…,h−1. This follows
by iterating the displayed equation. Call that condition the gate.
If toggling 0 changes whether the gate passes, then at one of the
two fixed choices for bit m, toggling 0 changes the answer. This
follows by comparing the four Boolean outputs.

For 3 ≤ m < 2h, excluding m = 4, use the following contexts.

* **Odd m = 2s+1.** Start with the empty background. The gate passes
  with 0 white. A black at 0 puts the right edge at physical site s
  on tick s, exactly on the gate.
* **Even m = 2s.** For odd s use the empty background. For even s
  (here s ≥ 4) put a pair of black sites at m−3 and m−2. With 0 white
  the gate passes in either case. For the pair, in moving coordinates
  its first two sites stay black and the next stays white, directly
  by the equation above.

To see the obstruction for even m, let zᵢ(t) be the bit at i+t.
The two rows differing at site 0 always agree at zᵢ for i > 0
and are always opposite at z₀, by left XOR. Hence the difference
at z₋₁ switches precisely on steps for which z₁ is white, since

    z₋₁(t+1) = z₋₁(t) XOR (z₀(t) OR z₁(t)).

For the empty background this makes s switches up to tick s.
For the pair it makes s−1. Indeed z₁ first reaches the left edge
of the pair at tick s−2, then reaches the white gate at s−1.
The number of switches is odd in either construction. At tick s
the site z₋₁ is the gate, and s < h. This proves the claim.

The remaining small or boundary cases follow directly.

* At m = 2h, use the right edge of a lone black. At m = 0 or 1,
  its first two sites in the moving frame are black from tick one.
  At m = 4 and h ≥ 2, y₄ is black on tick two and stays black,
  since y₂ stays white from tick two.
* At m = 2 and h ≥ 3, place an initial black pair at −3 and −2.
  The sites −3,−2,−1 in the moving frame stay `110`. So y₀ toggles
  on every tick and the two choices stay opposite. Both y₁ values
  are black by tick two, making the y₂ values opposite from tick three.
* At m = 2 and h = 2 the target is site 0. Start with black −2
  and −1. Toggling site 0 gives countdowns zero and one at tick
  two. This distinguishes all positive output caps.

For the exceptional two-step colour problem, suppose sites 1 and 2
are white. A direct substitution gives the output at 0 equal to the
initial bit at −2 regardless of site 0. If site 1 is black its label
reveals site 0. If site 1 is white and site 2 is black, its countdown
is one or at least two according as site 0 is white or black. Thus
input cap two suffices to omit site 0. At input cap zero or one,
compare black sets {2} and {0,2}. All other labels agree but
the two-step output colours differ.

## What can be skipped on an individual row?

For exact input and output, let B be the **actual answer**, including
−1 for white. One adaptive procedure needs western reach at most

    min(h+B+1, 4h−1)    if B < 3h,
    4h                  otherwise.

Ask for caps 0, 1, …, 3h in order, reusing the inputs already read.
Stop at the first unsaturated answer. If all caps saturate, read the
last western site and use the full rule. Equivalently, grow the binary
cone west until the alternating run ends, using the special saturation
test for the last step. This is a statement about input information.
It gives no running-time advantage by itself.

These reaches are best possible in the worst case for each B.
For white use the right edge of a lone black. For 0 ≤ B ≤ 3h−2
use the isolated-label pair at D = h+B+1. At B = 3h−1 use the
larger answer of the pair at D = 4h−1. At B ≥ 3h choose the initial
western countdown equal to B−3h on a full-speed front. Any nonnegative
value is possible by varying how far the alternating stretch continues
west. A different value leaves every label strictly east unchanged.

[Independent check](horizon.py) · [output](horizon.txt).
The script uses ordinary Rule 30 rows, then waits for the next white
to measure the countdown. It checks 10,528 witness pairs over h = 1
through 64 and all 32 raw words for the two-step colour exception.
Run `python3 horizon.py` to reproduce it.

## Extension to a less informative input

Suppose now the output cap K may exceed the input cap L. Both are
finite. The results for K < 3h still hold, since the binary cone already
suffices and all lower bounds there work on fully labelled rows, with
the stated exception for K = 0.

For K = 3h+T, T ≥ 0, the following gives **all sufficient sets**.
Put p = j−4h. Require every site from p+1 through j+h as before.

1. If L is 0 or 1 require p too.
2. For each distance t = 1,…,T, require either p−t itself or a site
   p−k with 0 ≤ k < t, k even and t−k ≤ L.

The least western reach is consequently

| Condition | Western reach |
|---|---:|
| L = 0 | h+K |
| T = 0 and L ≥ 2 | 4h−1 |
| All other cases | 4h + 2 ceil(max(0,T−L)/2) |

Indeed an even depth k extends coverage through k+L. For L ≥ 1,
an extra odd depth just beyond this even k cannot improve on k+L.

**Necessity.** At L ≤ 1 place black sites at p+2,p+4,…,j only.
Turning p black changes no other input label. It raises the initial
countdown at j from 4h−1 to 4h+1 and hence the output from 3h−1
to 3h+1 before clipping. This forces p.

For the second requirement start a full-speed front at p. Make
the t sites from p back through p−t+1 alternate, ending black at p.
Flip p−t to change A(p) from t−1 to at least t. This changes
the desired output. East of p the adjacent black pair at p,p+1
protects all input labels from the change. West of p−t nothing
changes. Between them only the listed even depths can detect the
flip, because more distant countdowns are already saturated.
Thus at least one of the specified sites is needed.

**Sufficiency.** The ordinary colour cone lies in the known interval.
Trace the requested black countdown backwards through the one-step
rule. It is either given by a local constant, or copied from a single
black predecessor 0, 2 or 4 sites west with the corresponding change
−1, +1 or +3. The tests selecting the branch use colours alone,
since a black countdown is zero precisely beside a western black.
At each intermediate step those colours are available from the original
binary row from p through j+h. Indeed after r backward steps the
westernmost query is at j−4r and its remaining h−r ordinary steps
use sites no farther west than j−4r−(h−r).

If the trace reaches the starting row at s, then s−p is even and

    A_h(j) = A(s) + j−s−h.

To clip at K it therefore suffices to read A(s) up to T+s−p.
Scan back to p. If the alternation lasts that far, p is black and
the remaining question is A(p) up to T. Requirement 2 answers it
one distance at a time. If the scan has reached k changes for even
k, the site p−k is black and its label tells whether the scan
continues through t whenever t−k ≤ L.

Finally, when p is omitted, L ≥ 2. Its colour is readable from
p+1 if that site is black, or from p+2 if the first is white and
the second black. If both are white the alternating scan from any
black s ≥ p+2 must stop before p. The only branch test at p would
be the first four-site jump, already ruled out by the white p+1.
This completes the classification. In particular a fixed finite
input cap cannot give a full output countdown at any fixed radius.

The [same check](horizon.py) exhausts the extension for h = 1,2 and
T,L = 0,…,3. For each triple it tries every subset of the T+1 candidate
western labels at p,…,p−T, keeping p+1 through j+h. It groups raw
inputs by their visible labels and tests whether each group gives a
unique answer. The 240 tested sets over 475,200 raw rows agree with
both directions of the criterion.
