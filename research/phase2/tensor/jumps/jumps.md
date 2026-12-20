# From one-row parities to a last impossible window

[Jump.lean](Jump.lean) · [Odd.lean](Odd.lean) · [Returns.lean](Returns.lean)

## The change of reading

Write L,W,C,E for sites −2,−1,0,+1. A report at t has destination f(t)
and parity J(t). If E is white take f(t)=t+1 and J=W. If E is black take
f(t)=t+2 and J=L XOR (NOT W). In both cases

    J(t) = C(t) XOR C(f(t)).

At white E this is the Rule 30 update. At black E the next centre is
NOT W. The identity behind [R303](../onset/trial.md) gives
C(t+2) = L XOR C(t) XOR C(t+1), proving the second case. R300's
[other parity formula](../onset/last.md) branches on the next centre
colour. Here the current east chooses the step before seeing any target.

For a trial A let d = C XOR A. A report passes exactly when d(t)=d(f(t)).
Thus if two consecutive error bits differ, the first jump must be two and
the next pair of errors also differs. The errors then alternate and E
must stay black as long as the reports keep passing. On a seed tail this
cannot last forever by the kit's no-constant-column theorem. Consequently
the only two entire passing tails are C and its colour reversal. One
known centre colour anywhere on the tail selects between them. This
explains why the new test is suited to **periods**, which are unchanged
by reversal. It cannot by itself choose the correct colour orientation.

## Why overlapping windows determine a clock

Suppose the p+2 reports at s through s+p+1 fit one p-periodic trial.
If C(s) differs from C(s+p), then d(s) differs from d(s+p). Somewhere
between them two consecutive errors differ, so E must be black at both
s+p and s+p+1. This forces C(s+p)=0. Thus a locally consistent window
can conceal a loss of a black bit at lag p but can never conceal a gain.

If all these windows fit, even with unrelated choices, the count of black
cells in a moving p-window never increases. Each disagreement lowers it
by one. There are at most p such drops, so eventually the centre repeats
at lag p.

Suppose s were the last drop. Compare its passing trial against the
now periodic centre beginning at s+1. The errors at s+1 and s+2 repeat
p ticks later. They must differ, since if equal then the checks at s and
s+p would force equal errors there too. Thus E is black from s+1 through
s+p+1. All p centre colours from s+1 through s+p are white. Their
repetition violates the no-constant-column theorem. This proves the
converse from the specified start.

For **odd** p stop at s+p instead. A hidden disagreement at s still
forces black E at s+p−1 and s+p. If the next two lag comparisons both
agree, the same argument gives alternating errors starting at s+1,
returning to the same error exactly p ticks later. This requires p even.
For odd p at least one of the next two windows must therefore also
contain a disagreement at its first comparison. Each of those two
possibilities forces E black at s+p+1. The no-gain argument applies
again and a last disagreement cannot exist.

For the full p+2 window at the last disagreement s, fix **any** positive
shift r. If every report returned at t+r+kₜp for its own kₜ ≥ 0, the
single trial A(t)=C(t+r) would pass all of them, since the destination
offset and sign would be the same. This contradicts the failed window.
The same reasoning works for just the reports in a contradictory loop.

## One fewer report can lose the transition

**Hand argument on unrestricted rows.** These examples establish a limit
for the local test using the jump equations alone. They do not claim
optimality for the singleton. Each has one wrong first bit and a nonconstant
p-cycle from tick 1. The kit's Rule30Realization permits the indicated
centre with the indicated initial right half. Finite versions need only
the corresponding light cone.

* Even p ≥ 2. Take C(0)=0 and from 1 repeat p−1 whites and one black.
  Start with only +2 black on the strict east. E is white at 0 and black
  at 1 through p. Set A(0)=0 and for t ≥ 1 flip the actual colour on even
  ticks only. This is a p-cycle from zero. Its errors are equal at ticks
  0 and 1, then repeat at distance two. The p+1 reports at 0 through p
  pass. Every later window can choose the actual tail.
* Odd p ≥ 3. Take C(0)=0, with black at ticks p−2 and p in the repeating
  block 1 through p, and initial strict east white. E is white through
  p−2 and black at p−1. In the proposed repeating block turn the final
  black white and extend it back to zero. Only the comparison endpoint
  at p could expose the error in the first p reports. The jump at p−2
  is one and the jump at p−1 is two, so both miss it.
* For p=1 the new parity must vanish at each tick. The two-tail result
  already rules this out on the seed.

[Direct forward checks](certificates.py) cover the two families through
p=64. The finite graph checker compares all 21,824 possible p+2-report
windows through p=5 against the complete set of p-colourings. A graph
cycle is independently checked by cancelling its endpoints and summing
its parities.
