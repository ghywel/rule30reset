# The 18-site return cannot be repeated on a genuine east

The [research map's third question](https://un1crom.github.io/rule30/rule30-research-map.html#alternation)
refers to [Nersissian's two returns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30GateTrapBranching.lean).
One return takes **28 white samples, hence 56 physical ticks**. This differs from the 112-tick lag of the first question.
Start the prescribed centre at 0 and alternate each tick. The 18-bit pivot is 22119 with the low bit at site +1.
Its two loops have gaps `555553` and `555355` between successive black observations at +1 on white ticks.
The opening and closing observations are black.

## From the specified entry window, the two branches have different costs

The kit proves that an initially empty right half driven by alternating bits starting black
has prefix 49415 at tick 293. Reset our tick count there to zero. The centre is now white.
Fix these 18 bits and allow **every possible** continuation beyond them at the reset.
This tests a necessary condition for the original trajectory. Its true eastern tail is just
one of those choices.

In the kit strip the listed access controls lead to the pivot after 26 sample intervals
(52 ticks). For a single evolving east the exact earliest dates are as follows.
Only even dates count as visits. Each row of the table is a separate minimisation.

| Required observations | First possible start | First possible finish |
|---|---:|---:|
| Pivot alone | 58 | 58 |
| Pivot, then pivot again 56 ticks later, intermediate readings free | 94 | 150 |
| Same pair with gap word `555355` | 94 | 150 |
| Same pair with gap word `555553` | 114 | 170 |

**Why sharp.** A 19-site strip permits the first arrival at 52. Keeping 20 sites
already rules out every even date below 58. A [genuine row](checks/branches.txt)
attains 58. The two longer [witness rows](checks/access.txt) attain both specified
words including both pivots. Each witness is replayed by the truth table.

[The exclusion check](access_pair.py) uses two finite formulas. The first allows
any even start from 58 through 92, with no constraint between the pivot visits.
The second allows every even start from 94 through 112, requiring `555553`.
For a last observation at tick L the initial cone has L+18 free sites before
imposing the entry window. It loses one eastern site at every tick. Each child
has eight clauses, one for each input triple, imposing bit number 4a+2b+c of 30.
A selector implies all observations for one chosen start. At least one selector
must be true. The cones contain all possible influences and extend freely beyond
their eastern endpoint. CaDiCaL 3.0.1 rejected both formulas. Both LRAT proofs
passed cake_lpr and lrat-check. [Digests](checks/access.txt) record the cases,
formula and proof hashes, then the attaining rows. These checks cover the finite
formulas. Their translation into a Rule 30 question is the cone argument above.

## Why two consecutive returns fail at any age

**Computed exclusion.** No single initial eastern half, even infinite, can equal the pivot at ticks 0, 56 and 112.
The first visit need only match the first 15 bits. All intermediate observations are unconstrained.
Thus **none of the four orders** can keep the three boundary windows. This restriction applies to every putative
singleton visit, no matter how it was reached.

[Replay](branch_returns.py) with Python 3. At width w store the possible low w bits as integers.
Initially keep every state with the required low bits. For each state x and each tick t the next state
with exterior zero is the low w bits of

    ((x << 1) | (t & 1)) XOR (x | (x >> 1)).

If the top bit of x is zero, also include the answer with its top bit toggled. These are precisely the
children produced by the two choices for site w+1. Reimpose the 18-bit pivot every 56 ticks. A genuine
east half supplies an allowed choice at every step, so an empty set suffices.

| w | Initial low bits | Tick 0 | 56 | 112 | 168 |
|---|---|---:|---:|---:|---:|
| 28 | 18 | 1024 | 150 | 146 | 146 |
| 29 | 18 | 2048 | 147 | 0 | — |
| 29 | 15 | 16384 | 147 | 0 | — |

The last two nonempty width-28 sets agree as sets. Every further interval can reach the same set.
Finite branching therefore gives an infinite relaxed path through all the pivot dates. This proves
minimality of 29 for this particular test. No intermediate readings are requested in that comparison.

**Sharpness on real rows.** Reducing the requested widths from (15,18,18) to (14,18,18), (18,17,18)
or (18,18,17) allows all three observations, even with a finite east. Each projected word on its own
also has a genuine east with both endpoint pivots. The script replays these examples by literal Rule 30.

## If only the samples are kept

All eight orders of three words have genuine finite eastern witnesses in
the script once the pivot condition is dropped. Each word is a rotation of `355555`. Sixteen repetitions of
either contain fifteen whole copies of `355555` bracketed by black observations. This is already excluded
by [N19's checked computation and K87's independent review](../../../wheel/block-orders/claudeCloud-appraisal.md).
No new replay of the large certificate was required. The existence of an infinite mixed order on a genuine
east is a separate question. A seed would additionally have to supply the western half.

The two 98-tick swap blocks in the same map entry are a different family. [R243 and R246–249](../../../wheel/swap-choices.md)
already found the sharp limit of 83 white samples, across all orders, without imposing any pivot or seed requirement.
