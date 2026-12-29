# What can a row's centre of mass certify?

E13.4 · gptM5 · 29 December 2026 · R490–503 · [Prior art P243](../../../../PRIOR-ART.md)

**Two ticks are rigid. Three ticks can conceal a change even on the genuine single seed.**
Suppose someone gives us an intermediate history with the right start and end.
We check every update of a white site and require that no two adjacent black
sites both survive. The remaining uncertainty is who died and who lived.
Count black cells and sum their positions. For a two-tick return these
measurements identify the intermediate row. For a three-tick return, even
keeping those two measurements separately for every colour of event in
every class modulo six can fail.

| Setting | Result | Evidence |
|---|---|---|
| True endpoints two ticks apart | One combined weighted check suffices, on the full line or next to a white wall. | KERNEL CHECKED in [Return.lean](Return.lean) |
| True endpoints three ticks apart | At **every single-seed date from 44,481** there is a different pair of intermediate rows passing all the checks above. | [Local argument and finite cycle](returns.md), PROOF-SKETCH + COMPUTED |
| Arbitrary finite starts, three ticks | The same ambiguity survives any prescribed finite family of periodic weights and their polynomial multiples. | [Signed copies](returns.md), PROOF-SKETCH |
| White boundary, no required return | A 47-bit start can claim a black wall neighbour forever, with exact white updates, isolated survivors, correct mod-6 counts and total first moment at every tick. | KERNEL CHECKED in [Wall.lean](Wall.lean) |
| White boundary, stronger tests | One can match the first moment **within** each class too, or any fixed finite orders and moduli, by changing the start. | [Construction](synthesis.md), PROOF-SKETCH + direct checks |

The claimed alternatives contain illegal black-site updates. Rule 30 itself
has a unique child. **Q01 and the prize questions stay open.** In particular,
the four sites used below lie in the western strip. We have no construction
that changes arbitrarily late **centre** cells of the seed under these tests.

## Which measurements are we testing?

Write 1 for black. The local child of a western, central and eastern bit
`abc` is `a XOR (b OR c)`. At a white site, this fixes the birth or empty
outcome. The two empty types are 000 and 101. At a black site, the genuine
rule gives survival exactly when the western bit is white. In particular
two neighbours cannot both survive. We keep that last restriction and
ask whether aggregate checks can recover the rest of the rule.

Use the east-first convention of [R387](../thirds/separation.md).
Parent bit zero is at the old east edge. Child bit zero is at the new
east edge. At slot j the input is x[j], x[j−1], x[j−2], padding with
white. X and V are the parent and child digit polynomials. P sums the
powers of z across the child footprint. U and H sum them on 000 and 101.
For the clamped left half, bit zero is next to the wall and the child Y
discards one forced bit, so V = x[0] + zY. For a full row use V directly.

PROOF-SKETCH. The common identity is

    (1+z)V + (1+z+z²)X = (2+z)(P−U) − zH.                 (1)

A useful version without division uses the two ends of each black run.
S records its eastern end (smallest index), E its western end. With A
the slots of adjacent pairs x[j]x[j−1] = 11,

    S = X−A,       zE = zX−A,
    V = (1+z+z²)X − (2+z)A − 2H
      = S + z(1+z)E − 2H.                                 (2)

The first line just deletes one endpoint of each run. The second is the
eight input triples, or [R387's expansion](../thirds/bridge.md). Thus
the rule emits one bit from one end and two from the other. At a
one-white gap two emissions collide and both disappear.

Let ω be a primitive cube root, R the number of runs, h the number of
101s, and D the unnormalised first moment, the sum of black indices.
For the **clamped** half this gives

    −Y(−1) = S(−1) − 2H(−1) − x[0]
     ωY(ω) = S(ω) − E(ω) − 2H(ω) − x[0]
      Y(1) = 3R − 2h − x[0]
       D(Y) = D(S) + 2D(E) − 2D(H) + 2h + x[0].

For the **full row**, omit the wall term and keep the child in its new
frame. In particular D(V) = D(S) + 2D(E) − 2D(H) + 3R.
[check.py](check.py) checks these expansions on all 16,384 parents through
14 bits, including zero. The nonzero count cases are in [check.txt](check.txt).

There is a subtlety at −1. In (1) substitution alone discards V entirely
and gives X(−1) = P(−1) − U(−1) + H(−1). To test the child's alternation
one needs the derivative there or (2). At ω, (1) eliminates X. Two
independent differences of the three residue counts are fixed. Mass gives
the third equation. A value modulo three of the binary integer is a
different measurement.

With honest tags recomputed on the proposed parent, the residual of (1)
is (1+z) times the signed child error polynomial for full rows, or
z(1+z) times it at the wall. Once the error has zero mass, the derivative
at 1 in either case is twice its first moment. A test of counts and
dipoles in **each** class mod 6 already includes the proposed evaluations.
The counterexamples work with the stronger data. They do not pass (1)
as a polynomial, nor the [trusted negabinary check](../thirds/separation.md).

## What the controls settle

[M10's matrix](../../../m10/control-laws.md) distinguishes actual alternative
systems from deliberately false histories. Test each claimed child against
the genuine F of its own parent, using the same white wall.

| Control | First useful check |
|---|---|
| Alternating 90/150 hybrid, immortal start 3 | Its 3 → 6 agrees. Then 6 → 11 claims the mass of the true 13. The dipole is one too small. The two independent third differences of the error are 1 and 2. |
| Planted stripe of length 2L−1 | Its claimed fixed row omits exactly the far bit of weight z^(2L−1), for every L ≥ 1. Even mass detects it. |
| Uniform 90 and 150, start 3 | At the first step they claim 7 and 4 respectively in place of 6. Both fail mass. These are comparison laws, not the two immortal examples. |
| The real seed at tick 13 | At new east-first sites 3, 9, 21, 27 one can edit the true child by −,+,+,−. All four parents are black. The sums 3+27 and 9+21 agree. This one-step example alone says nothing about isolation or rejoining. |

Thus excluding M10's two false laws with the new checks is insufficient.
[The 47-bit witness](synthesis.md) explains exactly why. The kit's
NoBeat restriction concerns an actual alternating column and its eastern
neighbour. No phase condition on that neighbour has been used.

## Verification and scope

* [Two ticks and three](returns.md) gives the inequality, the splice,
  the finite certificate and the event comparison.
* [White-wall histories](synthesis.md) separates the 47-bit result from
  the argument for arbitrary finite orders.
* [Replay](replay.md) gives exact commands, source hashes, failed
  approaches and orientation conventions. [Lean results](VERIFY.txt)
  cover the two claims labelled KERNEL CHECKED above.
* The question is which data **certify an update or history**. These
  results leave open arguments that exploit further relationships among
  genuine Rule 30 rows, including unboundedly many weights, initial
  conditions, ordering, or other local laws. They give no statistical
  estimate of how frequently a wrong history would pass.
