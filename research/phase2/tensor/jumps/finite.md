# An effective alternative on the actual seed

**Lean checked in [FiniteGap.lean](FiniteGap.lean).** At every a ≥ 0, the interval [a,2a+184) contains
at least one of the following entirely within it.

* A temporal 00 or 11 at the centre.
* The word 1001101000100110 at +1.

The point is an explicit finite window with **no hypothesis about the
future**. The separate Lean proof in [Seven.lean](Seven.lean) has a
shorter additive constant after an unspecified cutoff and assumes
eventual alternation.

## Starting a finite trial

If the first alternative fails, the centre alternates throughout the
interval. Let b be the first black centre there, so b ≤ a+1. Drive the
actual right half of row b forever with alternating centre colours starting
black. For as long as the observed centre alternates the driven half
agrees with the physical one, by induction on ticks. Only this agreement
on the displayed interval will be used.

Index the white ticks from zero, so sample k is tick b+2k+1. On each
sample and the following tick, the +1 pair is A = 00, B = 01 or D = 11.
A D is a pulse. There is one among samples 35 through 39. The kit’s Rule30UniformEntry.gate_words forbids five consecutive
samples without a pulse. Let the pulse tick be q, with b+71 ≤ q ≤ b+79 ≤ a+80.

From this pulse on, the successive gaps in sample units are governed by
the kit's Rule30UniformEntry.nine_pairs. It applies at each pulse on the
**driven** right half. The allowed consecutive gaps are

    22  24  25  33  35  45  52  53  55.

In particular gaps continue indefinitely on that half, and a gap d means
the next pulse is 2d physical ticks later.

## Forcing a gap 5 nearby

Let d be the gap starting at q. If d is 5, take y = q. If d is 4,
a gap 5 starts at y = q+8. Otherwise d is 2 or 3. Set n = q+2d.
Then 2n ≤ 2a+172. On [q,2n] the actual centre repeats at lag 2d.
By Rule30MaskedJen.finitary_jen, the centre OR the east cannot also
repeat everywhere at this lag on [q,2n). Consequently there is a white
centre tick s in [n,2n) whose east differs from its value 2d ticks
earlier. That is a discrepancy in the driven pulse stream.

Let x be the first pulse from q with a gap different from d. It
exists, since otherwise the pulse stream would repeat every 2d ticks
from q, contradicting s. The changed gap is larger by the nine-pair
list. Up to but excluding x+2d the pulses still follow the original
rhythm. Thus x+2d ≤ s < 2q+4d and x < 2q+2d. If d is 3 the change is
to 5, so y = x. If d is 2 the change is to 5 or to 4 followed by 5,
so y = x or y = x+8. In all cases a gap 5 starts at y < 2q+12.

The pulse gap forces the marker at ticks y−3 through y+12, as in
[the local argument](proof.md). The local rules required from y−4
through y+12 apply on the physical interval since y ≥ q ≥ b+71 and
y+12 < 2q+24 ≤ 2a+184. This proves the alternative. It cannot select
the first alternative by itself. Ruling out the eastern marker in
one such interval after every cutoff would suffice to exclude period two.
