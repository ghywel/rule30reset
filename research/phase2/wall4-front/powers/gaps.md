# Three adjacent observations around a covered centre

R191–R192 · [Main result](README.md) · [Frozen checker](carries.py)

**Conditional on eventual alternation of the single-seed centre.**
Write $L=x_{-1}, R=x_{+1}, V=x_{+2}$. The centre is omitted.
The following two combinations are especially simple.

$$A=10L+7R-V,\qquad B=87L+147R-12V.$$

**Exactly one would be dyadic and the other irrational.** Consequently
for exactly one of these combinations both powers, at bases 2 and 3,
would be algebraic. Each constituent column would still have at least
one transcendental power by Jen and four exponentials.

This is a **PROOF-SKETCH** using older **COMPUTED** width-43 component
data. The finite return blocks were independently recomputed in R191.
A dyadic number is an integer divided by a power of two.

## The block calculation

Use a sufficiently late black-centre tick $T$ just before a kick. Write
$U$ for binary column values starting at $T$. A kick means site +1
black on the following white-centre tick. Measure time in pairs,
beginning with B,W as in [the main note](README.md). Let $D_d$ be the
base-four fraction with digit 1 at exactly those pairs starting a gap
of $d$ samples between successive kicks. All other digits are zero.

**COMPUTED.** Starting with each possible right word of width $2d+2$,
drive with an alternating centre and keep exactly the words with
kicks at samples 0 and $d$ and none between. A black tick has −1 black.
A white tick has −1 opposite +1. The $2d$ bits at each site, first
bit most significant, give the following integers.

| Gap $d$ | Starting words tested | −1 | +1 | +2 |
|---:|---:|---:|---:|---:|
| 2 | 64 | 11 | 6 | 2 |
| 3 | 256 | 47 | 26 | 22 |
| 4 | 1,024 | 191 | 98 | 14 |
| 5 | 4,096 | 767 | 418 | 366 |

One extra gap-four block gives 46 at +2. Its first white tick starts
with `10000` to the east, excluded after 35 pairs by
[EastInverse.lean](../bridges/EastInverse.lean), `no_exception` and
`inverse`. The width covers even the last +1 reading at tick $2d+1$.
The remaining possibilities for kick gaps are excluded by the kit's
[gate observer](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30GateObserver.lean)
and `golden` in Rule30PeriodTwo.

Read the four identities from these blocks.

$$
\begin{aligned}
3D_2&=97-93U_{-1}-72U_1+6U_2,\\
3D_3&=-242+174U_{-1}+294U_1-24U_2,\\
D_4&=-20+20U_{-1}+14U_1-2U_2,\\
3D_5&=208-144U_{-1}-264U_1+24U_2.
\end{aligned}
$$

For example, multiply the third line by $4^d$, then subtract the same
expression at the next kick. For each table row the constant contributes
$-20(4^d-1)$ and the three integers supply the remaining terms. The
result is 64 for gap four, zero otherwise. Divide back and repeat.
The bounded last term tends to zero. The checker verifies the same
integer identities on all rows. For any integer linear form $F$ we have
$F(U)=2^T F(x)-m$ with integer $m$, so rationality and dyadicity are
unchanged by moving the start.

## Which combinations are rational?

The kick sequence under the hypothesis must be aperiodic. Otherwise
column −1, given by the kick complement on white and 1 on black,
would be periodic too. By the [exterior classification](../../../wheel/exterior-defects.md)
and [R69](../../../m9/exterior-grammars.md), a sufficiently late tail is
in the 829-window trap or one of the two variable components X and Y.
We use the recorded classification, without rerunning width 43.

| Regime | Gap alphabet and structure | $D_2$ | $D_3$ | $D_4$ | $D_5$ |
|---|---|---|---|---|---|
| Trap | 3, 5 | 0 | irrational | 0 | irrational |
| X | `25` and `33535555` | irrational | irrational | 0 | irrational |
| Y | `45` or `4525` then a run of 2s | irrational | 0 | irrational | irrational |

A rational marker fraction would have eventually periodic digits.
Here is why each nonzero type in the table would then recover a
periodic kick sequence.

* In the trap every intervening gap other than the marked kind is
  the same length.
* In X, 2 marks the start of each `25`. Between these blocks the
  excursions are fixed. Two successive 3s mark each excursion uniquely,
  with the remaining space filled by `25`. Between consecutive starts
  of a 5 the distances 5, 7, 8 and 11 identify respectively no intervening
  gap, `2`, `3` or `33`.
* In Y, successive starts of a 4 are separated by $9+2n$ for `45`
  followed by $n$ gaps of 2, or 22 for `4525` followed by three. These
  lengths distinguish the complete blocks. Distance 11 between starts
  of successive 2s locates the 4 two samples after the first start.
  The other distances are 2 and 7. Each 5 is four after a 4 except
  for the second 5 of `4525`, distinguished by a preceding 5 at distance
  7. Thus either marker locates all the 4s.

Eventual absence of an allegedly nonzero type also forces a periodic
tail or violates the indicated block rules. This proves the table.
In particular vanishing $D_4$ gives $A(U)=10$ while vanishing $D_3$
gives $B(U)=121$. The other quantity is irrational by the same
identities. A purely arithmetic distinction between the regimes
survives the cancellation of the unknown colours.

## Does a dyadic relation alone suffice?

**COMPUTED, inconclusive.** The proposed converse for a single form
was tested in [carries.py](carries.py). A dyadic full-column form has
integer tail values $m_t$ at all sufficiently late ticks. Their range
is bounded by the sums of negative and positive coefficients. They obey
$m_{t+1}=2m_t-F(\text{current bits})$. Conversely any bounded path
of such integers gives the true tail form by telescoping.

Store the carry and the row from −1 to $w-2$ inclusive. Permit both
exterior bits at each update. Each infinite path eventually stays
in a strongly connected component. The gcd of cycle lengths gives
the phase modulus there. If at least two sites are fixed at each
phase, Jen excludes the component. In every other component check
whether every internal edge changes the centre.

| Form | States at width 10 | Cyclic components | Excluded by Jen | Sizes still open |
|---|---:|---:|---:|---|
| $A$ | 19,456 | 8 | 7 | 1,246 |
| $B$ | 252,928 | 10 | 8 | 1,864 and 4,469 |
| $-93L-72R+6V$ | 176,128 | 10 | 8 | 3,269 and 4,970 |
| $-144L-264R+24V$ | 443,392 | 12 | 10 | 643 and 663 |

The last two rows are controls from the other gap markers. At each
tested width from 4 to 10 some surviving component has an internal
repeat at the centre. This does not establish a physical trajectory.
The stronger sum-and-difference test in the main note bypasses this
ambiguity by requiring the actual positions of the binary digits.

Run `python3 -B carries.py`. R191 stdout SHA-256
`b522ec099a1e9dc66ad689028c89939405efc3183074e0783c70f1485297da05`.
