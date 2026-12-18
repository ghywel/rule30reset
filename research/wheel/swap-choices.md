# Which choices can an alternating centre sustain?

**Recommended pull R243, W1.** Take the two 128-tick blocks below. Prove that every infinite
order requires black cells arbitrarily far west in the starting row. This would rule out an
entire class of possible period-two tails, including irregular ones. The unrestricted question
about an alternating centre would remain open.

**R246–R249.** [Forced-choice tests and the necessary black half-line](forced-choice.md)
give a partial answer to the last question below.

## What the two neighbours must do

At a white centre, Rule 30 takes the XOR of its two neighbours. To turn black, those neighbours
must disagree. At a black centre, only the western neighbour matters. It must be black to turn
the centre white. Hence a candidate sequence at site −1 prescribes exactly what site +1 must
show at every white tick. Call a black reading at +1 a kick. A gap of 3 puts kicks at samples 0 and 3, with two
white readings in between. That is six physical ticks from one kick to the next.

Start at a white centre at tick 0. Sample 0 is that tick. Gap `g` contributes one white tick then
`2g−1` black ticks at −1. The corresponding eastern readings are a kick followed by `g−1` whites.
The next kick begins the next gap. Each block starts with a kick.

## Why passing every listed test can be misleading

Tigran Nersissian with Claude proved that every order of the following blocks passes
[`GE2FamilyWords`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/1502ba0/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSwapBlocks.lean)
at every horizon. The two blocks are `35` or `53`, followed by `355553555`. Each has eleven gaps
summing to 49 samples, or 98 ticks. The theorem concerns a necessary condition for alternation.

**COMPUTED, sharp.** Starting at a block boundary with a completely free eastern row, at most
**83 consecutive samples** can match any such order. A row attains this with `53` first and `35`
second. In the [full-row replay](swap_row.py), ticks 0 through 166 alternate. At tick 166 the
three central sites are `000`. Tick 167 stays white. No finite-support assumption enters the upper
bound. The lower bound uses a specially chosen finite row, with no requirement of an earlier history
or of descent from the single seed.

The [test](swap_deadline.py) gives the first site east of the centre 84 readings. Only the pairs
of positions (3,5) and (52,54) are variable, with opposite values within each pair. This represents
all four orders simultaneously. The last sample is tick 166. The exact cone narrows from 182 free
cells to 16, leaving its last row unrestricted except for the reading. Every infinite right half
restricts to such a cone, and any assignment at the start extends by white beyond it. CaDiCaL's
refusal passed both cake_lpr and lrat-check. The 83-sample witness replays by the literal truth table.
The [receipt](data/swap-deadline.json) records the row and hashes. The certificates cover the
encoded instances. The translation from blocks to constraints is explained here.

**Independent, weaker check (PROOF-SKETCH).** The [old eastern tests](exterior-tails.md#which-short-readings-can-actually-certify-entry)
already exclude `5555335`. This occurs across the join before any noninitial `53` block.
If the second and third blocks both start `35`, gap word `53535` runs from sample 44 to 65.
By 65 the eastern row has entered the closed set of 829 windows. The word `355535355553` then
runs from sample 80 to 132. [K56 and the later certificate analysis](../m9/late-pair.md#L40)
forbid it starting nine or more samples after entry. The 83-sample bound is stronger and does
not depend on these older tests.

## A harder pair with real eastern witnesses

Use [R130's isolated wheel pieces](block-orders/isolated-wheel-orders.md). Let X be `3555`
and Y be X followed by `355555`. They take 18 and 46 samples respectively. Make **one choice
every 128 ticks**, putting X before Y or Y before X.

| Choice | Gaps, with the three pieces separated | Samples | Ticks |
|---|---|---:|---:|
| 0, XY | `3555 3555 355555` | 64 | 128 |
| 1, YX | `3555 355555 3555` | 64 | 128 |

All 16 four-choice orders have actual eastern witnesses. Each order specifies eight X/Y pieces,
so this follows by restricting R130's verified nine-piece census. It gives 256 matched samples
per order, with a different starting row allowed for each. Physical realisation at unbounded
lengths is open. The power of two makes the cuts align with dyadic clocks. No clock synchronisation
is assumed.

**Lean checked on the M5.** [Finite checks](WheelPair128.lean) and [sequence proofs](WheelPairTrace.lean)
use the kit's tests, its sideways reconstruction and its lag witness.

1. `tape_GE2FamilyWords` proves that **every** infinite order passes at **every** horizon. The
   automaton returns to state 50 after each block. Each possible pair avoids the thirty words
   and the six endings that suffice to exclude both infinite families of forbidden words.
2. The two western traces differ at just four offsets, 78, 82, 88 and 92. Number the original
   western cells from depth 0 at site −1. Once choices before block n agree, the two choices
   at n disagree exactly when the starting rows disagree at depth **128n+78** (`choice_bit`).
   The earlier bits are already fixed by the earlier trace. This uses the first-difference mechanism
   behind S47 and the kit’s swap-block reconstruction. Outside a finite starting row that bit must be white,
   fixing the next choice.
3. `overlap_cost` gives a width bound even for a finite observation. Suppose two copies of
   a p-block word start the schedule and it keeps matching its shift by p for r further blocks.
   The next blocks also agree for their first 78 ticks. A nonzero starting west supplying
   these (2p+r) blocks and the next 78 ticks must have width **at least 128r+79**.
   Indeed, after 128p ticks the outermost black has moved west by 128p. The two rows must
   differ by that new edge. Rule 30 carries their first difference to site −1 at unit speed.
   Their observed agreement lasts at least 128(p+r)+78 ticks, giving the bound.
4. `unbounded_overlap` rules out any order with unbounded r. The all-white west cannot start
   either block since it cannot supply a black at tick 1. For a nonperiodic example, start
   with the single choice 0 and replace each prefix U by UUU1. These nested prefixes give
   r at least the length of U. They have arbitrarily long strings of 1s and infinitely many
   0s, excluding eventual periodicity. The example is a hand application of the theorem.

## The remaining test

Take any completed choice prefix. Reconstruct the starting row from the trace by writing
`C[-1](t) = 0`, `C[0](t) = tape(t)` and
`C[j+1](t) = C[j](t+1) XOR (C[j](t) OR C[j−1](t))`. The starting bit at depth j is `C[j](0)`.
The zero boundary works because the western neighbour is already black whenever the centre is black.

**First target.** After a proposed finite end, choose each successive block to make bit 128n+78
white. Prove some other bit in the reconstructed tail must be black, for every starting prefix.
The one-bit choice alone can always be satisfied. The other 127 positions in each block must
all stay white as well. The overlap bound already disposes of schedules with arbitrarily long
initial repeats of the stated kind.

A concrete sufficient bound would be a uniform limit on how many consecutive wholly white
128-cell chunks can follow a completed prefix. If that bound fails, it only eliminates the
uniform version. A prefix-dependent limit would suffice. Equivalently, the minimum number of
black bits in the first 128n reconstructed cells over all n-choice prefixes must grow without
bound. If it stayed bounded, the finitely branching tree of prefixes under that weight bound
would have an infinite branch, giving a finite western seed. This last equivalence is the
bounded-weight compactness argument in the spirit of the kit's `Rule30SparseEscape`.

## Replay

Use Python 3 with the wheel scripts' dependencies and the three executables above on PATH.
The CNFs and LRAT files are generated outside the repository.

```sh
python3 research/wheel/swap_deadline.py /tmp/rule30-swap-check
python3 research/wheel/swap_row.py research/wheel/data/swap-deadline.json
```

For Lean 4.35.0, start at the repository root with kit 1502ba0 and its
`Ruliology.CellularAutomata.Rule30PeriodTwoSwapBlocks` target built in a scratch checkout.
Set KIT_LEAN to that checkout's lean directory.

```sh
OUT=$(mktemp -d)
export LEAN_PATH="$OUT:$(cd "$KIT_LEAN" && lake env printenv LEAN_PATH)"
for name in WheelPair128 WheelPairTrace
do
  lean -DwarningAsError=true -o "$OUT/$name.olean" "research/wheel/$name.lean"
  leanchecker "$name"
done
```
