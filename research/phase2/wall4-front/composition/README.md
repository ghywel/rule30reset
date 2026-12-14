# When flips meet in Rule 30

**Follow-up.** [Predict the next birth](sources/README.md) or [jump to a distant tick](../../../../viz/walls/births.html)
to see what can be computed without advancing every row.

[Interactive experiment](../../../../viz/walls/composition.html) · [Lean](Composition.lean) · [Reproduce the counts](check.py) · [W4](../../../../WALLS.md#w4-hearing-from-below)

**The answer depends on which single-flip information is available.** If you can start new single
flips on the evolving original row, there is an exact sum over space and time. Interactions act as
new sources. If all you have is the original, unmodified set of single-flip damage diagrams up to
the prediction time, even two of them can leave the answer underdetermined across backgrounds.

## Start with what actually changes

Let $X_t$ be the single-seed row. Its black endpoints are at $-t$ and $t$, so its span grows by
one site at each end per tick. A site inside the span need not switch every tick. Define the
change mask $D_t=X_t\oplus X_{t+1}$. A 1 records a switch of either kind. No stored history is
needed to calculate it. If the three parents are $l,c,r$, then

$$D_t(i)=c\oplus [l\oplus(c\lor r)]=l\oplus(\neg c\land r).$$

Starting from $X_t$, flipping exactly this set makes $X_{t+1}$. Advance the two copies another
$h$ ticks. Their difference is exactly $D_{t+h}$. Thus the owner's time question is a particular
simultaneous-damage experiment at each tick.

At genesis $X_0$ has just site 0 black. $D_0$ has sites $-1,+1$. The table lists **differences**
from the unaltered orbit, with each experiment starting on $X_0$.

| Ticks forward | Flip −1 alone | Flip +1 alone | Both together |
|---:|---|---|---|
| 0 | −1 | 1 | −1, 1 |
| 1 | −2, 0 | 1, 2 | −2, 0, 1, 2 |
| 2 | −3, −1, 1 | 3 | −3, −1, **0**, 1, 3 |

After two ticks neither single change reaches the centre, yet together they change it.
The first tick produced adjacent differences at 0 and 1 in the two single responses.

## One tick, any number of simultaneous changes

**KERNEL CHECKED** in `one_tick`. Write $F$ for one Rule 30 update, $x$ for any base row and
$d$ for any mask. Addition below is XOR and multiplication is AND. Set

$$
(L_xd)_i=d_{i-1}\oplus(\neg x_{i+1})d_i\oplus(\neg x_i)d_{i+1},
\qquad Q(d)_i=d_i d_{i+1}.
$$

Expanding $c\lor r=c\oplus r\oplus cr$ gives

$$ H_x(d)=F(x\oplus d)\oplus F(x)=L_xd\oplus Q(d). $$

The three terms of $L_x$ are exactly the isolated responses. The left parent always gets
through. The other two get through individually only when the opposite input to OR is white.
**Every adjacent pair of flipped cells toggles one prediction, at the left site of the pair.**
The correction depends only on which cells flipped. It does not depend on their colours.
A run of $k$ ones causes exactly $k-1$ errors in the isolated one-tick prediction. No two
different pairs can cancel one another here because their left sites differ.

This is the Rule 30 instance of [Bagnoli's Boolean Taylor expansion, pp. 4–5](https://arxiv.org/pdf/cond-mat/9912353).
For temporal masks the kit already gives the equivalent background-correction formula
[`difference_next`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30TemporalDifference.lean#L50-L65).
The variable-row extension follows by the same local truth table.

## A discrete integral of single-flip responses

**KERNEL CHECKED** in `composition` and `all_ticks`. At time $t$ keep the current masks $w^a_t$
of all active impulses, including those emitted earlier. Each travels alone against the
unperturbed background $X_t$. Let $d_t=\bigoplus_a w^a_t$. Compute

$$
b_{t+1}=Q(d_t)\oplus\bigoplus_a Q(w^a_t),
\qquad
b_{t+1}(i)=\bigoplus_{a\ne b} w^a_t(i)w^b_t(i+1).
$$

The second expression uses ordered pairs. For each adjacent pair of sites it counts contributions
from different waves modulo two. Mere overlap at the same site is insufficient. The first
expression avoids a quadratic loop over the waves. Individual waves already include their own
internal interactions, so subtract those terms by XOR.

Advance each wave to $H_{X_t}(w^a_t)$. At time $t+1$ add one new single-site impulse wherever
$b_{t+1}$ is 1. The sum is exact by the one-tick law and linearity of $L_{X_t}$. Induction
gives the result at every time. With $b_0$ the chosen initial mask, and $G(t;s,j)$ the whole
damage row at $t$ of flipping just site $j$ at time $s$ on the original trajectory, this says

$$ d_t=\bigoplus_{s=0}^{t}\ \bigoplus_{j:b_s(j)=1} G(t;s,j). $$

This is a causal nonlinear sum. The later source positions are computed as we go. The browser
computes it separately from the direct joint run, using that run only to check the answer.
Keeping all these impulses usually costs more than two direct runs. There is no time skip here.

There is a shorter sum if we relax the requirement that all the flips start on the same row.
Order the initial flips arbitrarily. Let $y_k$ be the initial row with the first $k$ flips
already made, so $y_0=x$. Then

$$ F^h(y_m)\oplus F^h(y_0) =
   \bigoplus_{k=1}^m \left[F^h(y_k)\oplus F^h(y_{k-1})\right]. $$

Each bracket is a single-flip response. Every intermediate row occurs twice and cancels.
Here the interactions are hidden in the **changed starting background** of each successive
experiment. The source formula above keeps a common background throughout.

A useful criterion follows. The original single waves alone give the correct **whole history**
through $h$ exactly when the cross term of those original waves vanishes at every step before $h$.
This follows by taking the first nonzero cross term. An earlier mistake can cancel later, so a
match on just the final row gives less information.

## Two flips, an exact clock and complete separation

**KERNEL CHECKED.** For $a<b$ let $E_t$ be the joint damage XOR both individual damages.
Equivalently, $E_t$ compares the damage from flipping $a$ on $x$ to that from flipping $a$
on the background already modified at $b$. Each of those two fronts ends exactly at $a+t$.
They agree there and to the east. Their first possible discrepancy is one site inside.

Write $B_t$ for the single damage from $b$ and $e_t=E_t(a+t-1)$. Then `parity` gives

$$e_0=0,\qquad e_{t+1}=e_t\oplus B_t(a+t+1).$$

This one diagonal really is a running integral of **one of the original waves alone**.
For a single difference the bit immediately inside its eastern edge toggles when the common
cell beyond that edge is white. Compare this identity on the two backgrounds. The common
parts cancel, leaving precisely the displayed formula. See [the earlier one-flip calculation](../README.md#which-part-of-the-ruler-survives).

For the seed, the flip at $+1$ gives damage only at $t+1$ and possibly $t$.
At $t+1$ it is always present, and at $t$ it is $t\bmod 2$ (`stripe` and `edge`).

- With $a=-1$, $b=1$, these are the natural first flips (`temporal`). At site $t-2$ the error
  reads **0011 repeating forever**, since it accumulates the parity of $0,1,0,1,\ldots$
  (`interference_0011`). This is a moving diagonal. It says nothing by itself about periodicity
  at fixed site zero.
- With **any** $a\le-2$, $b=1$, the first front ends no further east than $t-2$.
  The second starts no further west than $t$. They cannot even be adjacent.
  **The independent XOR is exact everywhere for all time** (`no_error`).
- For adjacent flips on any row, $b=a+1$, the sampled bit of $B_t$ is its rightmost difference
  at every tick. The same parity law gives 0101 forever on the error diagonal.

The special stripe and the related inner period-four clock already occur in
[DamageReadout.lean](../DamageReadout.lean). The quantity here compares **four** trajectories
and measures the error from using two independent experiments on the same seed.

## What information is indispensable?

**COMPUTED counterexample.** On background A take black sites $\{-1,0,1\}$. On background B
add site $-2$. In both experiments flip sites 0 and 1. The two separate damage histories are
identical on A and B through tick 2, over the entire line.

| Tick | Flip 0 alone on either | Flip 1 alone on either | Both on A | Both on B |
|---:|---|---|---|---|
| 0 | 0 | 1 | 0, 1 | 0, 1 |
| 1 | 1 | 1, 2 | 0, 2 | 0, 2 |
| 2 | 0, 2 | 0, 3 | 0, 2, 3 | **−1**, 0, 2, 3 |

Thus no universal predictor from just the two original damage diagrams **through the target time**
can work on unknown backgrounds. The example does not preclude extra information from a known seed.

**KERNEL CHECKED, temporal case.** A whole mask of actual changes has extra structure.
Rearrange the first identity to get

$$x_{i-1}=D(i)\oplus(\neg x_i)x_{i+1}.$$

Start in the white sea to the right and read the mask westward with two bits of state. A nonempty
finite row ending at $r$ has its last change at $r+1$, so the starting boundary is identifiable.
The whole mask uniquely determines that finite row (`decode`, `finite_injective`). Recover $x$,
then apply $H_x(D)$. An arbitrary externally chosen flip set does not encode its background this way.

**PROOF-SKETCH, locality.** For all finite starting rows there is no fixed radius that suffices
to predict the next change at 0 from the change mask alone. Fix any radius $R\ge1$. In two rows set
$x_0=0$. Set sites $1,\ldots,R+1$ to all zeros in one and alternating $1,0,1,0,\ldots$ in the
other. Both have $D_1=\cdots=D_R=0$. Use the decoding formula westward to prescribe $D_0=1$ and
$D_{-1}=\cdots=D_{-R}=0$ in both. Fill all remaining cells white. Now $H_x(D)_0=\neg x_1$, giving
opposite answers. This construction varies the starting row. For the single fixed seed the kit
separately excludes an eventual radius-one rule for every positive time lag
([`no_eventual_elementary_difference`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30TemporalDifference.lean#L382)).

## Why fixed pair corrections cannot suffice over long times

For a fixed horizon $h$, each output is a Boolean polynomial of the initial flip indicators.
Translating by a fixed background and XORing the unchanged answer preserves its highest degree.
The kit proves that degree is $2h-1$ for $h\ge2$ on varying inputs
([AlgebraicDegree](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/equivalents/Rule30Equivalents/AlgebraicDegree.lean)).
Thus no bounded interaction order on the **original** switches works at every horizon.
At two ticks the centre has a genuine triple term on sites $-1,1,2$. In the second update,
the middle parent's leftmost term $x_{-1}$ multiplies the right parent's product $x_1 x_2$.
No other term cancels it. This explains why iterating a quadratic law can require ever higher
orders in a one-shot formula. The degree statement ranges over arbitrary masks. It does not
give a complexity lower bound for the one natural orbit.

## How quickly the independent prediction loses accuracy

**MEASURED on a specified finite sample.** Take each $t=0,\ldots,127$, start the two copies
at $X_t,X_{t+1}$ and run each flipped site separately on $X_t$. At each horizon $h$, score every
site in $[-t-1-h,t+1+h]$, pooling cells rather than giving every row equal weight.
The last column is the Pearson correlation between the two binary masks.

| Ticks forward | Wrong / scored | Error | Correlation |
|---:|---:|---:|---:|
| 1 | 4,367 / 16,896 | 25.85% | 0.482 |
| 2 | 3,794 / 17,152 | 22.12% | 0.556 |
| 4 | 7,923 / 17,664 | 44.85% | 0.101 |
| 8 | 8,683 / 18,688 | 46.46% | 0.068 |
| 16 | 9,422 / 20,736 | 45.44% | 0.090 |
| 32 | 11,568 / 24,832 | 46.59% | 0.068 |
| 64 | 15,649 / 33,024 | 47.39% | 0.052 |

On the first 8,192 natural masks the one-step identity counts 16,813,125 mistakes in
67,141,632 sites (25.04%). These are deterministic finite counts. They establish neither statistical
independence nor an asymptotic limit. The first correction is simple even where the uncorrected
picture rapidly loses predictive power. The W4 questions about typical westward speed and information
rate remain open.

## Verification

Run `python3 check.py` from this directory. The impulse check covers all 1,024 pairs of five-bit
background and perturbation through eight ticks, with white outside. Its direct reference uses the
ordinary packed Rule 30 update. The separate scalar truth table covers all 64 local assignments.
The parity check spans 128 backgrounds, five separations and ticks 0 through 24. The seed examples
are also replayed through tick 128. All tests use finite support with space to expand.

`Composition.lean` imports only the kit's `Rule30Realization` (which imports `Rule30Jen`).
With those two modules from kit `4eb0a06` built and on `LEAN_PATH`, use Lean 4.35.0 to run
`lean -o Composition.olean Composition.lean` and `leanchecker Composition`.
The general identities, two moving-edge results and injectivity passed kernel replay.
The finite error table and the varying-radius construction are separate from those Lean results.
