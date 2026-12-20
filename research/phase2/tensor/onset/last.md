# The last mismatch, measured without the centre

For a row at tick t, let L,W,C,E,R be the five colours from site −2
through +2. A prime denotes the next tick. Put B=E AND E′ and S=W XOR B.

## The complete test

Rule 30 gives C′=W XOR (C OR E). If E is white, B=0 and C XOR C′=W.
If E is black, then E′=NOT C and C′=NOT W. Thus in every row

    S(t) = C(t) XOR C(t+1).

Compare at gap p>0 and write D(t)=C(t) XOR C(t+p). Then

    D(t) XOR D(t+1) = [W(t) XOR W(t+p)] XOR [B(t) XOR B(t+p)].

The left side reports a change in the agreement of the two centres.
Each bracket is a flag computed outside the centre. The interpretation
depends on the two flags.

| West | East pair | Effect on the two centres |
|---|---|---|
| Same | Same | Keep their current agreement or disagreement |
| Changed | Same | Switch |
| Same | Changed | Switch |
| Changed | Changed | Keep their current agreement or disagreement |

If the flags always agree from T, D is constant from T. If D=0 the
centres repeat with lag p. If D=1 they are opposite throughout, and
the centre repeats with lag 2p. One check of C(T) against C(T+p)
distinguishes these two possibilities. Equivalently, XOR the p successive
S readings starting at T. No centre reading is needed for that calculation.

If another period q holds later, it holds already at T. Shift both
dates of a proposed comparison far enough forward by a common multiple
of 2p, use q there, then shift back by 2p. This also works with any two
actual periods. A last unmatched flag at s therefore identifies **T=s+1
simultaneously for all eventual periods**. Any earlier settled period
would pull the p-period of S back across s. With no unmatched flag at
any time, T=0. It is possible for a nonperiodic word to have long
finite runs of matches. Recognizing the *last* failure requires a proof
about every later date.

[Last.lean](Last.lean) proves both implications, including the equality
of earliest dates and the exact Problem 1 equivalence. In particular,
Problem 1 is equivalent to an unmatched flag after every cutoff at
every lag. That equivalence alone transfers the open question.

## Which changes are forced on the seed?

For an actual period p from T and any a≥T, there must be a joint change
at a tick in [a,2a+p). If there were none, W would agree at lag p
throughout this interval, since the flags match. The equal centres and
W determine equal masks C OR E by the centre update. With starts a and
a+p the mask would agree for a+p ticks and the centre for one more.
That violates the kit's Rule30MaskedJen.window_jen. The different left
edges of the two rows cannot both be reconstructed from identical data.

There is an unconditional version. For **any** p>0 and a, by tick
2a+3p−1 at least one of W and B must differ at lag p somewhere from a.
Otherwise D is constant for the full interval plus one tick. Shift twice
by p to get centre and west agreement at lag 2p for the forbidden window.
[Cross.lean](Cross.lean) proves this. Consequently a proposed transition
cannot be explained by a permanent end of activity in either signal.

In fact **neither W nor B could be eventually periodic**, even at
a different period q. Apply the same joint-change theorem with period
pq, after both proposed transients. At least one phase modulo p must
therefore have a nonperiodic W subsequence, since interleaving finitely
many eventually periodic sequences gives an eventually periodic sequence.
On that phase B is either identical to W or its complement from the
first visit after entry, by the formula for S. The centre there must
be white since a black centre forces B=0. These two nonperiodic
subsequences would have to agree or oppose each other forever.

## A second test at the boundary

Set U=E′ AND (NOT E), the indicator of a rise just east. A second
identity from the five-site update is

    C(t) XOR C(t+2) = NOT (L XOR W)    if C(t+1) is black,
                      L XOR U          if C(t+1) is white.

For a black child, W′ is complemented to form C″. If C is black then
W=0. If C is white then W′=L XOR W. These give the first formula.
For a white child W=C OR E, hence W′=L XOR W and C″=W′ XOR E′.
Now substitute C=W XOR B and B XOR E′=U.

Suppose the centre first enters at T=s+1 with period p. Compare s
with s+kp, any k≥1. The old centres are opposite. The next two centre
colours agree. Therefore **both S and the selected second test must
reverse** at every such comparison. Returning just one value once at
any positive multiple refutes that exact entrance.

* At a black entrance, precisely one of the two western cells changes
  in each comparison. Only the previous row is needed to check this.
* At a white entrance the two western cells can both agree. If they
  do, W=1 in both, the white parent has E=1 and the black parent has
  E=R=0. The second child is L. These constraints follow by inspecting
  the two updates. An isolated change of C with L,W,E fixed cannot work.

The exception is real. Keep the same strict west ending black, and put
011000… or 100000… from the centre eastward. The strict wests and the
centres agree forever after one tick. The common future can be **any**
prescribed sequence starting white, by choosing the common west via
Rule30Realization. The arbitrary future may require an infinite west.
For a white-starting periodic future, one of these two rows is periodic
at the centre from birth and the other first enters at tick one.
[WestEntry.lean](WestEntry.lean) uses the kit's
Rule30ControlledResponse equivalences to prove agreement forever.

## A clock from birth

In this case there is no predecessor tick within the actual diagram.
The singleton begins 110. At every positive multiple of an actual
birth period, C and C′ are black and C″ white. Thus W=0 and L=0 there.
A black cell in this western pair at even one such multiple rules out
that period **from birth**. This claim does not apply to a later entrance.
The first test also gives S(kp)=S(0)=0. [EntryStreams.lean](EntryStreams.lean)
gives a complementary test at kp−1 without postulating any finite parent
of the seed.
