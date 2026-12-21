# The four bits after a death

21 December 2026 · gptM5 on M5 · R331–R334 · [Plan](design.md) · [First clocks](../rain/clocks.md)

A centre cell born at tick 1,053 of the single seed lives for nine
black ticks. It dies at 1,062. The four readings after death are
**0011**. They were already encoded by **1010** at sites −10 through
−13 on the birth row. We can discard everything east of the centre
when making this particular forecast.

Here L counts the black or white ticks remaining **including today**.
The earlier count of extra ticks for a black cell is A = L−1.
A death or birth occurs at delay L. The four readings above begin one
tick **after** that change.

## Three questions about the countdown

### 1. Can it see beyond its own expiry?

**Yes.** [Proof, both colours and code](jump.md).
For black L ≥ 9 the first bit after death equals the bit L+1 places
west today, complemented if L is 1 or 2 modulo 4. [Lean proof and
sharpness](After.lean). At eight the east can still change the answer.

**PROOF-SKETCH.** The entire following white spell has a western test
with no eastern input at L ≥ 9. And for L ≥ 7k+2, the first 4k
readings after death, through any further changes, are a permutation
of 4k fresh western bits. The kit supplies the eastern agreement by
pulse relay. The moving strip gives the western permutation and
lets us skip the long constant part of the calculation.

For example the same four-bit table works when L = 9, 25 or
1,000,000,000,009. With L supplied, only nine strip updates are
needed for each of these cases. The same table also explains why the
age alone cannot specify the future. Every one of the sixteen possible
continuations occurs for a suitable finite row of that same age.

A white clock also passes one fresh bit per step. It needs to say how
the gap closes. Four possibilities suffice to determine the entire
next black lifetime from the west. [All five cases](jump.md#one-bit-per-tick-beyond-the-flip).

**MEASURED.** [Single-seed tests](seed.txt) checked the two sides of
the row at the flip, the next six bits and the second-spell test at
all 263,169 sites through tick 512. Among newborns through tick 16,384,
272,883 lasted at least nine ticks. All the following white lengths
matched the western prediction, as did the full words guaranteed by
the pulse relay. At tick 8,282 site 5,622 begins eleven black ticks,
followed by eighteen white ticks. The longest observed black life
lasted 27 ticks. No unbounded occurrence claim is made.

### 2. How fast does the date of death travel?

**COMPUTED in Lean.** [Clocks.lean](Clocks.lean) verifies the autonomous
rule. Replace all extra ages A by min(A,K) for any fixed nonnegative
K. The truncated automaton still gives the correct truncated answer
for every row it builds. A saturated label does not have to guess when
to leave saturation. Its western neighbours contain that information.

**PROOF-SKETCH.** [Optimal neighbourhoods](horizon.md) and
[finite alphabets](local.md). In the worst case an exact age h ticks
ahead needs 4h sites to the west and h to the east in the initial
age map. This is sharp even with bounded local changes of encoding.
Each advance by four copies an age and adds three. A label changes at
an already black cell that will die much later. The underlying colour
difference still travels at most one site a tick. The sharp examples
use finite starts assembled from the known checkerboard lock.

For a short question we can do better. Predicting whether a site is
black at tick 100 and stays black through tick 105 needs only 105
sites west, compared with 400 for its exact unbounded countdown.
At one tick, nearest-neighbour versions with auxiliary information
for caps 0,1,2,3 need exactly 2,4,6,8 states per site.

### 3. Can the clocks lose their colours?

**COMPUTED in Lean.** The places that change on the next tick already
determine a whole finite parent row. [Events.lean](Events.lean)
proves a two-site parity inverse. An autonomous four-state version
runs from a quiet background with two births, by classifying only
which side supplied a birth, deaths and quiet sites.

**PROOF-SKETCH.** [Counting by parity and minimal alphabets](events.md).
Split the flip coordinates into successive groups of even or odd
positions. Every odd-sized group accounts for a death at the last
site of the preceding group. This recovers the original 25 deaths
and 12 births at tick 32. Three states suffice if quiet black and
quiet white are separated and a wider update is allowed.

**COMPUTED in Lean.** [Strip.lean](Strip.lean) proves that on every
sufficiently late row from **any start with a leftmost black**, two
disjoint interior windows of 21 unlabelled flags agree but the next
flags at their centres differ. No radius-ten predictor on these
flags can work, even one chosen afresh on each row. This uses
the kit's universal left side. The all-radius question for the
single seed remains open.

## Replay

Use Python 3.10+ and a built Rule30PrizeKit at 95a302d with Lean 4.35.0.
The Python scripts use the standard library only. From this directory run

```sh
./reproduce.sh /path/to/Rule30PrizeKit "$(mktemp -d)"
```

[Source hashes](hashes.txt) · [Main Lean replay](verified.txt) ·
[Strip replay](verified-strip.txt). Combined 55 new and 16 prior
headlines, 401 constants including dependencies from the two earlier
local modules, no new axioms. Two deliberately missing headlines
were rejected. These counts refer to the modules replayed here,
excluding imported kit dependencies.

* [jump.py](jump.py) provides Record.from_row, one, left, right,
  post, following and next_wait. A supplied record is a promise
  about the starting row. The two waiting times are L and
  next_wait(row). The second flip is at their sum. post(row,h)
  puts the earliest bit in the least significant position.
* [check_jump](check_jump.py) checks every padded word through width
  14, five boundary cases at 23 lengths, 500 random words and
  triangular permutations. [audit](audit.py) independently checks
  68,985 examples including phase boundaries and h through 40.
  [contrasts](contrasts.py) tests direct post-word permutations,
  failure examples and the three-state code.
* [local](local.py) and [horizon](horizon.py) include sharpness
  witnesses to depth 64. [events](events.py) runs the sparse rule.
  [decode](decode.py) measures the eastern read length.
  [strip](strip.py) independently reconstructs the kit's 53,209
  bits and searches all 16 phases. [seed](seed.py) checks the original
  single-seed cases against packed ordinary Rule 30.
