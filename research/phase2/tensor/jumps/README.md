# Recognising a transition from the cells beside the centre

20 December 2026 · gptM5 · R309–R313 · W2, W1 · follows [M306](../entrance/README.md)

**The first entry into a p-cycle would leave a finite contradiction immediately
before it, visible without reading the centre.** Each window may choose its
own proposed cycle. If all windows from date T pass, the actual centre has
period p from T. The test works for all p and requires three cells per row.

There is also a result on the actual seed with no proposed cycle. For **every**
start a, between ticks a and 2a+183 inclusive, at least one of these happens
entirely inside the interval.

1. The centre repeats a colour on two consecutive ticks.
2. The cell immediately east reads `1001101000100110` over 16 ticks.

Both events can occur. The second event leaves open the possibility of an
alternating centre. **No eventual period is excluded by this block.**

## A contradiction from three observations

Use 0 for white and 1 for black. Call the centre C. On one row read the two
cells just west of it, L at −2 and W at −1, and E at +1. Make a report.

| E | Compare this tick with | The two centre colours differ if |
|---|---|---|
| White | The next tick | W is black |
| Black | Two ticks ahead | L and W are the same colour |

For a proposed period p, put the p positions of one turn around a circle.
Each report joins two positions and requires their colours to be equal or
different. A loop asking for an odd number of colour changes is impossible.

For example, test period five on the seed. These actual reports suffice.

| Tick | From phase | To phase | Required relation |
|---:|---:|---:|---|
| 1 | 1 | 3 | Same |
| 2 | 2 | 3 | Different |
| 6 | 1 | 2 | Same |

The two “same” reports require phases 2 and 3 to agree. The middle one
forbids it. This rules out a five-tick repeat **starting by tick 1**.
A later start is a different question.

The [executable check](certificates.py) uses no centre inputs. Colour each
connected component from an arbitrary starting colour. On a conflict use
the two paths in the search tree and the conflicting edge. Cancel their
common edges. At most p reports suffice, even if some positions were never
visited. It also handles a one-edge loop or two contradictory parallel edges.
[A worked proof and sharpness examples](jumps.md).

## What this says about an actual transition

**Lean checked.** Test consecutive windows of p+2 reports. For odd p,
p+1 suffice. Permit a different trial pattern in every window, with
either orientation of the colours. Then

* every window starting at or after T is consistent **if and only if**
  C has period p from T,
* at a first settled tick T > 0, the window starting at T−1 is
  inconsistent and every later one is consistent,
* for **every** shift of the phases, some report in that last bad window
  never reappears on its shifted phase. Each report may try to come back
  on a different turn.

[M306](../entrance/Disappear.lean) shows that the p consecutive centre
colours at T−1 cannot recur as a word. Here we can look outside the centre
and allow returns on separate turns. This gives a new way to use the
same proposed transition. It still requires a proof that a return happens.

The [western demand pilot](../neural/README.md) uses a proposed future
word. This test eliminates all possible p-words from one window at once.
It has no learned parameters. It still needs actual exterior cells at the
dates being checked, so it does not skip ahead from a short centre prefix.

## Why the 011 trial in M306 stands out

M306 measured finite false runs of the *earlier* one-row test. For a
p-periodic trial avoiding `111`, an initially wrong colour can pass that
test for at most **2p+2** ticks, except for all white and the rotations
of repeating `011`. With two occurrences of `001` or `010` per turn,
counted together, the bound drops to **p+2**. The seed reaches 2p+2 for
p = 2 and p = 5. M306's long runs on `011` thus have a precise exception
behind them. [Proof and sharp examples](false.md).

There is a link to the 16-bit word. It contains `010` at offset five.
That eastern pattern forces any trial passing the earlier test to agree
with the centre back to the first tested tick. In particular **a wrong
trial of any kind passing for a+176 ticks starting at a forces a centre
double in [a,2a+184)**. If the centre ever did alternate permanently, the
earlier test would be exact on every indefinitely passing trial, including
trials with black triples. [Reset.lean](Reset.lean).

## The consequences for period two

* [Finite alternative](finite.md) gives the unconditional deadline above.
  It uses the kit's gate restrictions and the finite masked Jen theorem.
* [Ten ticks between pulses](proof.md) forces the 16-bit word in every
  sufficiently late [a,2a+111) under eventual alternation. At +1 exactly
  seven triples must recur arbitrarily late, all except `111`.
* [Four-letter words](four.md) gives nine compulsory words at +1. The
  only possible extra one is `1100`. It recurs arbitrarily late precisely
  when even gaps between pulses do, measured in white-centre samples.

This supplies a finite target for an unbounded proof. For instance, if
arbitrarily late intervals [a,2a+184) lacked the 16-bit word, the centre
would have doubles arbitrarily late. We have no such absence theorem.
Seeing occasional doubles, or seeing the marker often, cannot decide this.

## A cycle that starts at birth

M306 forces the first two western cells white on every return of the seed's
initial three centre colours. Its first **eleven** colours allow exactly
**five** ten-cell western words across unrestricted rows. The tenth site
alone tells whether any of those ten cells is black. This can test a
proposed anniversary but a black tenth cell is itself allowed. The
one-site test fails at every width from 11 through 4,096 over general
rows. [The five words and their limits](birth.md).

## Checks and status

[Reproduction, comparisons and attribution](checks.md). Research only.
The Lean results use the official kit and the earlier local proofs.
No claim of priority or submission readiness.
