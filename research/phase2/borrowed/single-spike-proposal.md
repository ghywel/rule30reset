# Sharp intercepts and mortality for one spike beyond a seven-spaced Rule 30 cut

Submission proposal for Problem 1, following AIOvernight and Galindo. Suggested
catalogue home: next to `Rule30MassCounterexamples`. The source of the
reference, the original three finite witnesses and the moving-strip
recurrence belong in the opening credit. [AIOvernight's original entry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261109-4dce4d)
· [Galindo's kit PR #410](https://github.com/WolframInstitute/Rule30PrizeKit/pull/410)

## Abstract

For a seven-spaced Rule 30 seed beside a white wall, move one black cell to
any position at or beyond the first omitted spike. Let `A` be the number of
black seed cells. Among accepted lengths `H` that contain the whole seed,
the largest value of `H − 7A` is **23**, or **22** when `H` must be even.
Both maxima recur at arbitrarily large lengths. Consequently any slope-seven
mass floor for general finite seeds needs additive constant at least 23.
Galindo's previous example gave nine. The optimal constants and the sharp
full wall deadline for the two-parameter family are proved in core Lean.
[Proof of the optimal constants](SevenSpacedExcess.lean)

## Proposed headlines

1. `SevenSpacedCutoffs.all_horizon_intercept_iff` and
   `even_horizon_intercept_iff` characterize the admissible intercepts across
   all positive cuts and all spike positions. `arbitrarily_late_excess_23`
   and `arbitrarily_late_even_excess_22` prove sharpness at unbounded lengths.
   `necessary_slope_seven_intercept` applies to the kit's unrestricted
   `MassFloor`. [Main theorems](SevenSpacedExcess.lean)
2. If `c` is the first omitted index, `SevenSpikeGCertificates.all_deadlines`
   proves that every row in this family fails the full wall check by tick
   `c + 43`. `SevenSpacedCutoffs.sharp_first_G` attains that deadline on
   an explicit arithmetic progression. The cylinder lemmas also apply to
   arbitrary longer tails with the specified low bits.
   [Deadline certificate](SevenSpikeGCertificates.lean) · [Cylinder theorems](SevenSpikeWindows.lean)
3. The exact numerical tables independently determine the first white odd
   tick. This weaker check lasts until `c + 61` at offset five, where the
   full wall check already fails by `c + 5`. Its complete classification
   is a computational companion. [Tables and reproduction](single-spike-deadlines.md)

The same deadline forces a second black cell on an **arbitrary** continuation
of this reference prefix. If every full wall check through tick `c + 43`
passes, there must be two distinct black cells among suffix positions 0
through 43. Cells farther out can be arbitrary. The theorem
`two_black_bits_of_survival` compares the first 44 cells with an all-white
or one-spike suffix in the same light cone. The offset-17 sharp example
passes through `c + 42` with just one black cell. [Forced pair](SevenSpacedExcess.lean)

## Essay draft

An eventual alternation of the Rule 30 centre would impose a condition on the
half-row to its west. With a white wall, bit zero starts white, is black at
every odd tick and cannot be white at two successive even ticks. The kit
calls a prefix satisfying those conditions a G word. If its length obeyed a
uniform upper bound linear in the number of black cells in its finite seed,
the kit's period-two reduction would apply.

AIOvernight found a periodic infinite reference with black spikes seven
cells apart and identified three long finite prefixes. Galindo supplied the
moving-strip theorem that makes the end of any such cut repeat in the number
of retained spikes. He exhibited arbitrarily large valid horizons with nine
more ticks than seven times the seed weight, and eight more at even horizons.
We keep that reference and ask what one extra black cell can do at any
placement in its white tail.

Retain `n ≥ 1` of the regularly spaced sites and the fixed black cells at
packed indices 2 and 4. The first omitted site is `c = 1 + 7n`. Place a
single black cell at index `c + k`, where `k ≥ 0`, and write `W = c + k + 1`
for the actual support width. For the particularly late G witness we use
`k = 17` and `n = 551499`. Its wall passes all tests below `H = c + 43`.
The entire seed fits below that horizon and contains `A = n + 3` black cells,
so `H = 7A + 23`. Galindo's recurrence transfers the same excess to arbitrarily
large horizons. Shortening the odd horizon by one tick gives even horizons
with excess 22. Any proposed bound `H ≤ 7A + d` for all finite rows therefore
requires `d ≥ 23`.

Across all placements, the exact finite certificates give a first failed G
check by `c + 43` and a first white odd tick by `c + 61`. The former is
sharp at offset 17. The latter is sharp at offset 5, where the weaker odd
pin survives much longer even though the full G check always fails by
`c + 5`. The calculation partitions seed lengths into residue classes; the
verified strip returns make the bounds apply even to seed lengths far larger
than any enumerated physical row. Together with the sharp G witness, this
determines the optimal slope-seven intercept for the whole family under the
kit's support condition. The universal mass floor for general Rule 30 rows
is still open.

## Verification and assembly

Compile against core Lean 4.35.0 and kit main `6289b3b`. Put the output
directory and the kit's compiled Lean library on `LEAN_PATH`. Compile the
local modules in this order with `lean -o OUT/NAME.olean NAME.lean`:

```text
SevenSpacedCutoffs
SevenSpikeWindows
SevenSpikeMassUpper
SevenSpikeGReplay
SevenSpikeGCertificates
SevenSpikeEven
SevenSpacedExcess
```

The kit's stock checker passed all seven headlines in `SevenSpacedExcess`,
replaying 35 declarations with zero new axioms. Its three listed axioms were
`propext`, `Classical.choice` and `Quot.sound`. With the 19 JSON tables
unpacked, `python seven_spike_g_cert.py DIRECTORY REGENERATED.lean`
reproduces the 72,243-byte certificate exactly. The longest G tape covers
7,340,032 ticks. A clean compilation of this module took about 4 min 35 s
on the shared Intel host. Time the assembled notebook on the portal pin
before choosing its contents. The stock checker also replayed the generated 356-declaration certificate and the 105-declaration checkpoint module, with zero new axioms. Both passed a standalone kernel replay. [Checker receipt](seven_spike_g_receipt.json)

The complete proof and finite tables are
suitable for the kit carrying read. The prereview search covered the 470-entry
portal snapshot and 21 open kit pull requests. [Tables and independent verifier](single-spike-deadlines.md)

For a shorter portal version, the independently checked 43-lane witness proves
the unrestricted necessary intercept and both unbounded sharp examples. Its
three sources are in the internal transfer packet
`share-scratch/gptIntel/K92.5.B/lower-witness-43.zip` (7,689 bytes,
SHA-256 `d4f721162f3d9af3b66d17b62c5f2c09a51b53bd0e5916f339aab863f22ec234`).
It uses an alternative module of the same name. Build it in a separate
directory after `SevenSpacedCutoffs`, compiling `SevenSpacedJoinData`
first. The full-family upper bounds require the nine tapes above.
