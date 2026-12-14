# Pin the future without filling the pyramid

R176–R178 · 14 December 2026 · [Interactive experiment](../../../../viz/walls/pins.html) · [Wall 4](README.md)

**Yes. Keep both the colours you know and the combinations you know are possible.**
A cell marked `?` can still tell you something about its neighbours. On the single seed,
preserving those links corrected **1,909 of 3,783** wrong guesses eight ticks ahead in
one test. The links were still useful after a second eight-tick jump.

A pin is a certainty conditional only on the stated input. A guess can be scored
or rejected. It never becomes a pin merely by passing the checks.

**[Linked unknowns](links.md)** follows the remaining question marks.
[Choose a cell](../../../../viz/walls/links.html) to see what either answer would settle.

## Start with one row

Use 0 for white, 1 for black. The new colour is the left parent XOR the OR of the
other two. XOR flips the first bit if the second is black. To predict site $i$ at
tick $t$, all possible ancestors lie in $[i-t,i+t]$, a window of $2t+1$ bits.
Call this its cone. The initial row can be completely known while our shortcut
reads only a piece of it. A guaranteed answer must then survive every filling
of what we chose to ignore.

| Information available now | What to put in the future row |
|---|---|
| White run $[L,R]$ | White throughout $[L+t,R-t]$. |
| Black run $[L,R]$ | White throughout $[L+t,R+1-t]$ for $t\ge1$. The rightmost black masks its outside neighbour. |
| At least $2t$ whites from $L$, even $t$ | Copy the three bits just before $L$ exactly $t$ sites to the right. This still works when the white triangle has disappeared. |
| $2t-1$ whites between bits $a,b$ | The midpoint at tick $t$ is $a\oplus b$. For a black interior it is $1\oplus a$. |
| Alternating `101…01` of length 27, with any six bits immediately before it | At tick 32, copy those six bits 32 places east and put black immediately after them. |
| Different colours at $i-1,i$ | At tick 2 copy the bit from $i-2$ into $i$, regardless of the two eastern bits. |

**KERNEL CHECKED** in [Pins.lean](Pins.lean) for the midpoint and western copies,
including the general formula for both run colours and all positive times.
[Three extra pins](pin-waves.md) derives the formulas and explains how a correction
can be born every tick but cancel at even times. [Finite stripes](patches.md) gives
the **PROOF-SKETCH** for the 32-tick jump using the kit's checkerboard and period
theorems, proves optimality for a run seen in isolation and gives the full two-tick
test. The latter uses the known `Rule30FirstChecks.two_tick`.

**Example with no known middle bit.** On a partly filled future row take
`1 000 ? 000 1`. Two ticks later the answers at sites 2 and 6 have to be equal.
Both are $1\oplus ?$. Either can be black or white. A predictor saying `01` has
already failed. A known reading on one side fixes the other, however far apart
the sites are if the gaps scale with the time. The [chain proof](pin-scanner.md)
gives arbitrarily long examples where every smaller set of guesses passes, plus
an exact method for sparse unknowns on several rows.

## Turn an incomplete calculation into a forecast test

For three adjacent future cells starting at $i$, take the $2t+3$ ancestors starting
at $i-t$. Read only the first $w$ of them from west to east. Call that the prefix.
At a fixed $t,w$, make one reusable table. For each prefix, try all completions
and keep the **set of possible output triples**. Eight possibilities fit in one
byte. Equivalently start the [diagonal scanner](edge.md) in all possible states,
feed the known prefix from right to left and retain the last three outputs.
Every entrance is possible because the unobserved eastern cells are free.

At tick 64 of the single seed the cells from $-51$ east begin
`11110001111`. Eight ticks later at sites $-43,-42,-41$, the only triples
consistent with those eleven inputs are **010, 011 and 111**.

* The first cell is free, the middle black, the third free.
* The three separate guesses are **110**. Each uses its own eleven-bit prefix
  and takes the majority over completions, breaking ties by filling with white.
* **110 is impossible.** A black first cell requires a black third cell. The
  true answer is 111. This test alone cannot tell which guess to change.

Slide the table by one cell at a time. Two adjacent triples can coexist precisely
as output letters when their two shared colours match. Each triple is an arrow
from its first two bits to its last two. Keep arrows reachable from the left,
then remove those that cannot reach the right. There are only four possible
two-bit states. Include the last two individual prefix tests at the right edge.
A surviving path gives an entire word satisfying the local tests. If all paths
agree on a cell, pin it. An extra guess can be tested by removing every arrow
that disagrees with it. No path means a contradiction.

**Why this is safe.** The actual future is one such path. The two passes are exact
for the local constraints. They allow different triples to use different completions
of the hidden starting cells. This enlarges the possible set. It can leave holes but
cannot turn a wrong bit into a certainty. The forecast itself contributes no evidence
to the unconditional pins.

## Does it work on the seed?

**COMPUTED** by gptM5 on the M5. [pins.py](pins.py), frozen in R176. Start from
each seed age 64 through 319. Keep only sites whose entire ancestry fits inside
the starting row's growing support. The eight-tick test therefore covers
$\sum_{s=64}^{319}(2s+1-16)=94,208$ sites. The table below uses every one.
The ordinary simulated future is withheld until scoring.

| Bits read $w$ | Pinned separately | Pinned jointly | Wrong guesses | Of those, fixed with certainty | Wrong after repair | Rejected triples |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 4,566 | 5,074 | 26,702 | 0 | 26,702 | 803 |
| 11 | 42,537 | 52,031 | 15,905 | 962 | 14,943 | 7,477 |
| 13 | 82,273 | 89,771 | 3,783 | 1,909 | 1,874 | 4,336 |
| 15 | 93,367 | 94,131 | 294 | 254 | 40 | 279 |

These are overlapping observations on a deterministic orbit. Each test reads $w$
bits, but the scan as a whole can use much more of the row. The table compares
information retained at fixed local width. It makes no speed claim. In particular,
reading two extra bits separately can beat retaining the narrower triples.
The nine-bit row shows why rejecting a group and knowing how to fix it are
different results.

## Does the information last?

**COMPUTED** in [compose_pins.py](compose_pins.py), frozen in R177. Start instead
at seed ages 256 through 271. After eight ticks take the same joint pins. Compare
two ways of going another eight ticks, with no new readings.

1. Keep the fixed bits and treat all holes as independent.
2. Keep the allowed triples too.

For each version, scan possible intermediate rows east to west, carrying the
two neighbouring bits and the depth-eight diagonal state. Discard a transition
when it violates the next triple or has no continuation farther west. Record
both colours reachable at each target. The scanner computes the exact set per
cell for the stated relaxation. White padding outside this interval is harmless
because only cones wholly inside it are queried.

| $w$ | First jump pinned / 8,192 | Second jump from colours / 7,936 | Second jump with links / 7,936 | Additional pins |
|---:|---:|---:|---:|---:|
| 11 | 4,837 | 807 | 1,020 | 213 |
| 13 | 7,851 | 6,550 | 6,738 | 188 |
| 15 | 8,156 | 7,896 | 7,899 | 3 |

For example, from tick 256 with 13 bits per test the links force site $-199$
black at tick 272. The colours alone allow either answer. With independent holes
there is a permanent loss of information. Every free site $j$ can still flip
site $j+h$ at every later height $h$ by changing just that input
([`western`](Pins.lean)). Repeating the independent-hole calculation cannot
remove that uncertainty along its eastward path.

## How badly can local agreement mislead us?

**KERNEL CHECKED** in [`mirage` and `witness_image`](Pins.lean) for the two physical
histories. The consequence for overlapping tests is a **PROOF-SKETCH**.

For **every** $t=h+2\ge2$, start black at $-h$, set site $-h-1$ to
$1\oplus(h\bmod2)$ and site $t$ to a free bit $b$. All else is white. At tick $t$
the triple from site zero is

$$((h\bmod2)\oplus b,\;1,\;1).$$

Every site west of zero agrees in the two histories. Now use the $b=0$ future
and change **only** its centre. Every triple test of width $w\le 2t$ accepts it.
Triples containing site zero start at $-2,-1,0$. None reads starting site $t$,
so each can use the $b=1$ extension. Every other triple can use the real
$b=0$ row. This even passes the two-pass overlap check on the entire line.

The same construction permits arbitrarily many independent false choices.
Place copies of the $2t+5$ starting cells on $[-t-2,t+2]$ in disjoint translates.
Each neighbourhood of five outputs around a target depends only on its own copy.
Changing any subset of the target predictions therefore passes all the same tests.
For $m$ copies that leaves at least $2^m$ accepted predictions for one fixed
starting row. More passes over the same constraints cannot decide between them.
One needs a shared input history, a fresh reading, or a stronger constraint.

## Close the holes when the starting row is known

The kit's [eastern OR identity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30ConeNoiseStability.lean#L963)
and the western toggle give a small exact alternative. For a single cone write
the initial word as $a\,u\,b\,c$ with $|u|=2t-2$. Precompute two bits per $u$,

$$B(u)=F^t(0u00),\qquad G(u)=B(u)\oplus F^t(0u10),$$

where $F^t$ means the centre output of the cone. Then the exact answer is

$$a\oplus B(u)\oplus G(u)(b\lor c).$$

The last two cells are needed only when $G=1$. Of the $2^{2t-1}$ prefixes $au$,
exactly $2^t$ need this extra reading. Indeed each such prefix supplies exactly
two full inputs where flipping $c$ matters, both with $b=0$. The kit counts
$2^{t+1}$ such inputs. This is an exact count of words, with no uniformity
assumption about the seed.

[**jump.py**](jump.py) packs four two-bit entries per byte. At eight ticks it
uses **4,096 bytes**. The call `jump("1111000111101000111")` gives `111`.
A complete row can be processed by sliding the lookup. To advance the expanding
seed support, pad it by $2t$ white cells at each end before calling `jump`.
For a sparse query, only fetch the windows you need. The table builds once,
and the online pass constructs no intervening rows. Its size grows as $4^t$.
Reusing a small fixed jump still takes linearly many jumps in the elapsed time.
These results establish local skips and prediction tests. The distant centre
question remains open.

## Replay

Use Python 3.10 or newer with NumPy for the two experiments. The packed lookup
needs only Python. Run from this directory.

```sh
python3 -B pins.py
python3 -B compose_pins.py
python3 -B jump.py
lean -o Pins.olean Pins.lean && leanchecker Pins
```

Both programs checking masks compare all 65,536 pairs with explicit completions.
The table and the diagonal construction agree through five ticks for the registered
widths. The suffix counts agree through ten. The packed completion passed every
cone through eight ticks. Lean 4.35.0 replayed the module with only standard axioms.
The hand deductions are pending a separate worker's read.
