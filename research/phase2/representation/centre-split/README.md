# How much of a row decides the future centre?

R230–R234 · gptM5 · 17 December 2026 · [Arithmetic and proofs](arithmetic.md) · [Base −2](../signed.md) · [The five walls](../../../../WALLS.md)

**The two sides play different roles.** Flip just the western digit at distance $j$ and the
centre first differs exactly $j$ ticks later. The centre reads its eastern neighbour
only on white ticks. Often a single distance replaces the entire east for several changes of colour. The boundary of the
settled wheels can supply one extra western bit.

**[Beyond Lowry’s white gap](families.md)** extends this to arbitrary western references,
white arrivals that distinguish futures, and a three-bit code with eight actual seed examples.
[Four rows and period two](GapBudget.md) gives a separate test using only the west.

## An exact experiment at tick 64

Start with one black cell at tick zero. Read black as 1 and white as 0. These are the only
15 cells we need from tick 64, written from west to east.

```text
       west −12 … −1    pin    east +1,+2
          100001000010   1        01
                ↓
  tick      64–67   68–71   72–75   76
  centre     1111    0000    1111    0
```

**KERNEL CHECKED.** Keep the initial eastern pair `01`. The displayed centre sequence occurs
**if and only if** the pin and twelve western cells are as shown. All other cells can be
changed arbitrarily. This is [classify_444](Inverse.lean) for any Rule 30 spacetime.
In base −2 the entire western condition, including the pin, is one residue
$W\equiv3973\pmod{8192}$.

**Tick 77 is sharp.** Take the actual seed row at 64. Flip cell +3 alone, +7 alone, or any
other single cell east of +2. The centre is unchanged through 77. Flip +3 **and** +7 and
the centre first differs at 77. [Spot.lean](Spot.lean) checks the actual seed, all 2,048
choices on +3 through +13, the eleven single flips and that pair. Nothing farther east
can reach the centre by 77. This is an interaction of two changes in the sense of
[Wall 4](../../wall4-front/composition/sources/README.md). At this output bit the two
separate damage bits are zero, while the combined damage bit is one.

## Why the pin works

Rule 30 updates each cell by taking its left neighbour XOR the logical OR of itself and
its right neighbour. Write $x_i$ for the current bit at site $i$ and $c=x_0$ for the pin.

- On black the next pin is the opposite of $x_{-1}$. No eastern information gets through.
- On white it is $x_{-1}$ XOR $x_{+1}$. While the pin stays white, the first eastern
  black advances left one place per tick. Once it reaches +1 it stays there until the
  white run ends. One number $D$, its initial distance, tells us the entire input during
  that run. Use $D=\infty$ if there is no eastern black.
- The western half evolves by itself once the pin history is specified. So a white
  run followed by a black run needs just that single eastern distance. A black run
  before them also costs nothing extra if the starting eastern pair is `01`, since
  a black pin preserves that pair.

Here and below a run includes the current tick. A length of four means three more
ticks of the same colour, then a change on the fourth tick ahead.

| Starting observation | Exact forecast from it and the west | Where it is checked |
|---|---|---|
| White pin, first eastern black at $D$ | First white and following black lengths, including the return to white | [two_iff](Inverse.lean) |
| Black pin, east starts `01` | Black, white, black, including the return to white | [three_01_iff](Inverse.lean) |
| Black pin, first run at least nine ticks | Same three changes with no eastern observation | [three_runs](Runs.lean) and the kit's [nine_black](https://github.com/WolframInstitute/Rule30PrizeKit/blob/16a7c7d/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean) |
| Any nonempty finite row, one more eastern distance at the next white start after black | Three changes from black or four from white | [Arithmetic §5](arithmetic.md#5-reading-the-next-eastern-distance), PROOF-SKETCH and COMPUTED |

**The reverse direction matters.** Suppose the promised changes occur after a total of $H$
ticks. Given the same eastern observation, another row has those exact changes if and only
if the pin and first $H$ western bits agree. To see necessity, work backwards down the
triangle. Given a child, its middle parent and its eastern parent, XOR recovers the western
parent. At the pin we only need the OR of its two known inputs. Each reverse tick recovers
one further western bit. [undo_run](Inverse.lean) proves this step for arbitrary runs.
For sufficiency, [through_run](Runs.lean) transports the western agreement forward.

A third change from white cannot in general be read from $D$ and the west alone. In these
two padded rows the west and pin are white, and the nearest eastern black is at +5.

| West | Pin | East | First three lengths |
|---|---|---|---|
| 0000000 | 0 | 0000110 | 5, 2, 2 |
| 0000000 | 0 | 0000111 | 5, 2, 1 |

## What the four numbers add

Set $q=-2$. At age $t$ use the $t$ sites on each side, retaining their widths even if
they start with white. Let $g$ be the number of western sites between the pin and the
settled prefix. The digit nearest the pin has the smallest weight on the west and the
largest weight on the east.

| Part, west to east | Reading | Seed at 64 |
|---|---|---:|
| Settled wheels $S$ | $\sum_{k=g+1}^t x_{-k}q^{k-g-1}$ | −79,566,496,163,798 |
| Gap $U$ | $\sum_{k=1}^g x_{-k}q^{k-1}$ | −38,850 |
| Pin $c$ | $x_0$ | 1 |
| East $E$ | $\sum_{i=1}^t x_iq^{t-i}$ | 5,735,200,635,374,632,961 |

The west with its pin is $W=c+qU+q^{g+1}S$. The whole row is $E+q^tW$.
The **low end** of $W$ gives the western digits by congruences. The **sign and size**
of $E$ give $D$ without decoding the rest of its digits. The exact first change is
a single divisibility test. For example, from a black pin count how many times
$3W+1$ can be divided by two before becoming odd. At 64 this gives four. The
[derivation](arithmetic.md) gives the white test, how to carry the western digits
across a run and how to read a second distance.

### What settling actually buys

**PROOF-SKETCH.** Count wheels from zero at the moving left edge. At every tick the
new wheel $j$ reads old wheels $j-2,j-1,j$, with white outside. Compare the current
western prefix with its own state after 16 such autonomous updates. All the wheels
preceding the first difference are settled for a period dividing 16, since their
evolution is autonomous. The comparison uses no future centre cells. This is the
[exact return test of R145](../../vocabulary/settling-waits.md). The seed's certified
period-16 band extends through wheel 87,866. Outside that band a 16-step return is
still sufficient for those wheels that pass. A failed return may indicate a longer period.

At the **first** failure, hold the settled prefix fixed. The next bit $z$ evolves as
$a\mathbin{\mathrm{XOR}}(b\mathbin{\mathrm{OR}}z)$ with $a,b$ supplied by that prefix.
A black $b$ erases the old $z$. Hence one full turn gives the same bit $z_*$ from
both starting values. The actual bit at the failed return must be $1-z_*$.
If $b$ is always white the turn is identity or complementation. Identity could not
fail, and complementation prevents eventual 16-return, excluded in the certified band.
For other bands use the appropriate period, or check both starting values directly.

There is exactly **one bit** here. With fixed east and pin, the first western
difference at $-j$ reaches the pin at time $j$ with certainty by the left XOR.
Consequently $g$ free western bits would give every possible word of $g$ future
centre bits exactly once. Knowing the **maximal** settled cut fixes the outermost
of those $g$ bits if $g>0$. The first $g-1$ future bits can still be arbitrary
over such completions, and then the $g$th is forced. This is a statement about
completions of a row. The single seed itself has one history.

At tick 64 the gap is 16. Replacing site −16 with the settled value gives a centre
that agrees through 79 and is **guaranteed wrong at 80**. A change confined to the
settled block cannot arrive before 81. The 12-tick forecast uses none of that block.

## How far the checks go

**COMPUTED.** The Python forecasts agreed with a separate truth-table evolution on
every 15-bit padded row, 1,728 constructed cases with first runs up to 4,097 and the
seed at every age from 0 through 65,535. Some constructed cases repeat parameter choices. The all-white row stays white.

| Initial pin in the seed sample | With west and $D$ only, using the sufficient tests | With the extra distance when needed |
|---|---|---|
| 32,659 white | 29,883 give two changes, 2,776 give four | All give four |
| 32,877 black | 24,654 give one change, 8,223 give three | All give three |

At 32,198 the simple test gives 19 white, 2 black, 2 white, 3 black, then white at
32,224. In the full sample the first change came before time $g$ in 65,506 cases,
at $g$ in five and later in five. The other 20 had no gap. None of this estimates an
asymptotic frequency. We checked both possible input bits at every first failed
wheel in the sample and replayed 236 substitutions in the first 256 ages.

[sharp.py](sharp.py) asks a different question. It fixes the true west, drives the east
by the original pin history, and represents the free eastern bits by Boolean decision
diagrams. Until the first difference this driver is exact. A difference becomes possible
one tick after the first white pin for which +1 is variable. At 64, keeping zero, one,
or two eastern digits fixes the centre through 68, 69, or 76 respectively. At 128
keeping just +1 gives agreement through 137, four ticks past the simple guarantee.
The calculation stops at the first possible difference and verifies a witness by replay.

**Limits.** These are forecasts from an available row. Crossing one long run at fixed
output width can avoid iterating through its ticks. The required precision can grow with
the following run. Neither a fast construction of the single-seed row at arbitrary age
nor a proof about an eventually alternating centre follows.

## Replay

From this directory use Python 3.10 or later with assertions on, and Lean 4.35.0.

```sh
python3 forecast.py 64 --after 8
python3 east.py 32198
python3 replay.py > /tmp/centre-replay.json
python3 check_east.py > /tmp/centre-east.json
python3 sharp.py > /tmp/centre-sharp.json
shasum -a 256 /tmp/centre-{replay,east,sharp}.json
./check.sh
```

The three output digests in order are

```text
c23b6e6eafbfd0ccee9b3b6ae51f70941c2f69d8f8f0348d261e00bc573b03ad
23b13d381dff3273bac1800b2c827457a9b7afa7d073b8fef746193b147e0925
3cea34e452e5a33c8440f3cf80134e83e0bd24ddb575d128858daf552a102d5d
```

[check.sh](check.sh) builds the core Lean files in a temporary directory, runs
`leanchecker` and prints axiom dependencies. It covers the stated physical
implications, the western transfer and the example. The number formulas, period
reduction, inverse tables and Python programs are separate from these proofs.
Use `./check.sh --seed` for the additional named singleton theorems in [the follow-up](families.md).
