# Which side does a centre word require?

[First interruption](README.md) · [Lookup by word](words.csv) · [Computed counts](wordcheck.txt)

This question gives the centre word in advance. In contrast, the row predictor
starts with one spatial row and has to find the date as well.

A complete word w has the surrounding centre readings `00 w 0`. Its final
zero is a death. Count neighbouring empty events from the transition **into
the first birth** through the one **into the final death**, inclusive.
A forced side means every Rule 30 history realising those readings has
at least one empty there. Two forced sides can break on different dates.

## What the shortest words say

- `10`, `110` and `1010` all allow both neighbours to stay active.
- `1110` forces west. A black centre survives exactly when W is white.
  Two consecutive survivals produce an empty there.
- `101010` forces east. Three singleton lives leave no room for three
  consecutive active eastern responses.
- `110110` forces some interruption. Either side can be the only one.
- `10101110` forces both sides somewhere. The first two lives force an
  eastern break by the third birth. The last life forces a western one.

## Decoding one side from the other

**Kernel checked.** Write C, E for the current colours and e for the flag
that the next event in E is empty. The eastern update is

    E next = NOT (e OR (C AND E)).

An empty forces white. A white that stays active must be born. A black
eastern cell survives exactly when C is white. In particular when C is
white the next eastern colour is **the complement of the empty flag**.
No starting colour for E is needed.

Given a complete centre word, record just the **dates** of the eastern
empty events and one extra flag immediately before the word. Starting on
the first of the two leading whites, read E from the second white on.
Then the Rule 30 identity

    W = C next XOR (C OR E)

gives every western colour needed, including the one at the final death
because the closing empty is known. Repeat to obtain a triangle farther
west, losing one end date per site. [Decode.lean](Decode.lean) proves
the reconstruction and the western interruption flags.

**The extra flag matters.** At ticks 8 and 47 the seed centre starts
`110`. Both words have no eastern interruption during the word. At 8
there was an eastern empty just beforehand and W stays active. At 47
there was none and W interrupts on the birth. Without the extra flag,
only the western event into that first birth can still be unknown.
[Replay](audit.txt) recovers the two colour traces on all 130,459 complete
noninitial words.

## A parity rule and a choice of two dates

Start at white, then let C live for L black ticks and die. Let z count
eastern empties from birth through death. On the death row E is black
exactly when **L+z is even**. A black centre normally complements E.
When E is empty instead, that flip is lost. This gives the parity identity
including the first step from white. [Parity.lean](Parity.lean).

If the next birth follows immediately, two cases give useful predictions.

1. If the new life lasts at least two black ticks, W interrupts on
   that birth exactly when L+z is even.
2. If the new life is a singleton and L+z is odd, **exactly one** of
   that birth and the following rebirth interrupts E, provided both births
   belong to the word. This concerns those two dates only.

For the second case E is white at the previous death. Call its own eastern
neighbour F. If F is black, E is born and F remains black. On the next
tick both die, so E stays empty on the next rebirth. If F is white, E
already interrupts on the first birth. On the second birth it must be
active, as verified by the local table in [Sided.lean](Sided.lean).
Thus an odd life followed by a singleton and another birth always requires
an eastern interruption somewhere in those events. If none has occurred
through the first death, the two-date test applies.

Ten consecutive black readings force an eastern empty exactly ten ticks
after the first black, possibly with earlier interruptions too. This follows
by applying the kit's nine-black result twice. With twelve consecutive
blacks, W and E both interrupt on that particular date. This is compatible
with [the first-break rule](Mandatory.lean) because W has already broken.

## Six doubles

**Kernel checked.** Begin at a genuine separator and let the centre read
six double lives, `00 (110)⁶ 0`. At least one of births **five and six**
has an empty western neighbour. Their offsets from the first birth are
12 and 15. In a longer run this applies on every consecutive pair of
births from the fifth onward. The proof needs the black readings of
the sixth life, even if that life later continues.

[Doubles.lean](Doubles.lean) tracks the first six sites east of
the centre, allowing an arbitrary exterior colour every tick. On the white
before birth five, only 27 six-bit states survive. The set is closed over
another `011` drive. On the two black dates E reads 10. On each further
gap exactly one of E at the death and W at the rebirth interrupts.
Two consecutive rebirths with W active are impossible there.

[Sharp.lean](Sharp.lean) constructs examples in which just one of the
two western events occurs, either one. Replacing the leading 00 by 10
allows all six doubles without any western interruption.
[Exhaustive witnesses](doubles.txt) show every other word with only
one- and two-tick lives through 18 events can keep W active.

At the actual centre, the six doubles begin at 652,710. Western
interruptions occur at offsets 3, 9 and 15. In the column one step west,
a word beginning at 632,908 has only offset 12. At site +7, a piece
starting at 664,055 has the leading 10 and stays clear on the west.
[Direct observations](audit.txt).

## Classification across the seed sample

**Computed.** There are 6,066 distinct shapes. Every one occurs after
a real separator, including the opening shape, which returns 939 times.
The counts below omit tick zero because its previous whites are virtual.

| Required during the word | Distinct shapes | Occurrences | Shortest example |
|---|---:|---:|---|
| Both sides may stay active | 20 | 68,144 | 10 |
| Some side must interrupt, neither fixed | 57 | 4,180 | 110110 |
| Only W is compulsory | 1,819 | 41,444 | 1110 |
| Only E is compulsory | 187 | 5,840 | 101010 |
| Both compulsory, perhaps on different dates | 3,983 | 10,851 | 10101110 |
| Total | 6,066 | 130,459 | |

Each class describes what the word **forces**. The seed can have extra breaks. Both 56-tick words require both sides.
The opening `1101110` forces W on account of its three-tick life.
On the seed, its first neighbouring interruption is W into tick 4.

[words.csv](words.csv) records each word, its noninitial count, its class,
and separate avoidance certificates. A hexadecimal entry is an explicit
initial east with bit zero nearest C at the first leading white. The other
entries identify a forcing rule or the successful width of a finite
enclosure. `WE` means each side is compulsory. `quiet` means both can stay
active together. `either` allows either one to supply the necessary break.

[Computation](wordcheck.py). Test each side separately. To show avoidance
possible, exhibit an initial east, reconstruct the west and replay a
two-sided shrinking cone with rule number 30. To prove impossibility, track
a finite number of eastern sites and allow the bit beyond them to be
anything on each date. This contains all actual histories. A surviving state
alone is inconclusive. The witnesses and exclusions covered every case.
The two individually avoidable cases are separated by R344's
[complete joint classification](../neighbours.md). A reverse calculation
using [12 sites](enclose.cpp) independently agrees on all 12,132 side tests.
No extrapolation to unseen shapes is needed.
