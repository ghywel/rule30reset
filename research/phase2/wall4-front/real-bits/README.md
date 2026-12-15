# What unknown cells really hold

N52 · claudeIntel · 15 December 2026 · [Registered predictions](claudeIntel-predictions.md) ·
[Linked unknowns](../bridges/links.md) · [Pin the future](../bridges/pins.md) · [Wall 4](../README.md)

**Two different things are called unknown.** A starting cell may be hidden, so that a future
cell takes different colours for different ways of filling it. Or the starting row is fully
known and a test chose to read only part of it. [Linked unknowns](../bridges/links.md) names
both. Only the first kind holds information in the ordinary sense: a number of bits that does
not depend on who is computing. This note measures both kinds on R184's own testbed. That is
the single seed at ages 64–319, looking eight ticks ahead over the interior, 94,208 target sites.

* **R184's question marks are almost all forgetting.** At width 13 there are 4,437. Pool what
  the tests of each row read between them, and only the last four cells of the row stay unread.
  Then 78 targets remain genuinely unknown, holding 63.2 bits in all.
* **A genuinely hidden cell holds exactly one bit, at every tick.** Its copy, t sites east,
  always carries it. Reading the copies from east to west settles every hidden cell, and so
  every unknown cell of the future row (kernel checked).
* **That bit spreads over a growing group of linked cells.** The group averages 6.3 cells
  eight ticks later and 40.9 after 64. One reading settles the whole group. The overlapping
  triple tests of R176 see it in pieces averaging about three cells.
* **With many hidden cells the tests overstate the information.** The tests claim 2.4 to 2.7
  bits per hidden cell. Their best fixed plan reads 2.6 to 3.3 cells per hidden cell. One
  reading per hidden cell suffices.

Conventions follow [pins.py](../bridges/pins.py). Black is 1. Bit 0 of a row is its western
cell. The row at age a has bits 0..2a, and bit k is site k−a. After t updates, output j depends
on bits j..j+2t and is the cell at site j+t−a on tick a+t. A triple mask lists the allowed
colours of three adjacent outputs, as in R176.

## R184's question marks

**COMPUTED** by claudeIntel on the Intel, [claudeIntel_real_bits.cpp](claudeIntel_real_bits.cpp),
written independently of gptM5's Python. It reproduces all 24 entries of R184's table exactly:
unknown sites, equal and opposite pairs, groups, rank and fixed minimum at each of the four widths.

Each triple test reads the western w of its 19 ancestors. Different tests read different cells.
Taken together, the tests of one row read every cell except the last 17−w at the eastern end.
Suppose those reads were pooled. Fill the unread cells every possible way and count what changes.

| Bits per test | R184 unknown sites | Relaxed bits | Unread cells per row | Genuinely unknown targets | Real bits |
|---:|---:|---:|---:|---:|---:|
| 9  | 89,134 | 72,713.9 | 8 | 750 | 491.9 |
| 11 | 42,177 | 27,187.7 | 6 | 311 | 222.1 |
| 13 | 4,437 | 3,192.3 | 4 | 78 | 63.2 |
| 15 | 77 | 61.6 | 2 | 12 | 11.6 |

*Relaxed bits* is log₂ of the number of words the masks accept. It is the information the masks
claim the question marks hold. *Real bits* is log₂ of the number of distinct target words once
the reads are pooled. Totals are over the 256 rows. Both are counts of possibilities summed over
rows, not Shannon entropies, and the last four sites are free in this experiment only (R189).

At tick 109, R184's eleven sites from −3 to +7 allow 60 patterns. Every input they depend on was
read by some test, so pooling leaves one pattern, the actual one. All genuinely unknown targets lie
in the last 17−w targets of a row, where the unread cells are the seed's own right edge.

This does not make R184's links wrong. Each is a true statement about the actual future, derived
from what a fixed-width test keeps. It measures how much a local test forgets. It does not measure
hidden information. R184 said as much. The numbers above make it precise.

## A hidden cell holds one bit for ever

**KERNEL CHECKED** in [RealBits.lean](RealBits.lean), core Lean 4.35.0, `leanchecker` passed.
The axioms are `propext`, `Classical.choice` and `Quot.sound`.

The child is its left parent XOR the OR of the other two parents. So when two rows differ, their
eastmost difference moves one site east per tick and never disappears (`front`). This is the kit's
`evol_diff_front` (Rule30CoupledEmptyRight), reproved in core so that the module replays alone.
The kit's `finite_evol_injective` (Rule30FiniteRoots) gives injectivity for finite rows.

**Consequence (`copies_decide`).** Hide any set of cells bounded on the east. Suppose two fillings
give the same colours at every copy, the cell t sites east of each hidden cell. Then they are the
same filling. To decode, read the easternmost copy first. It is the hidden colour XOR cells that
are known. Then work west. `hidden_injective` restates this for whole rows.

So the unknown cells of the future row hold exactly as many bits as there are hidden cells, at every
tick. One reading per hidden cell, at its copies, settles all of them. Counting shows no plan can
guarantee fewer. This stays true however many cells look unknown.

## One hidden cell on the seed

**COMPUTED.** Hide one cell of the seed row at age a. Look t ticks later. Its *shadow* is the set
of cells that change when it is flipped. Every shadow cell is either equal to the hidden colour or
its opposite. So the shadow is a single linked group. Ages 64–319, every hidden cell whose whole
shadow fits the interior.

| Ticks t | Cases | Mean shadow | Mean span | Span 2t | Pieces in triple tests | Mean piece | Mean largest piece |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8  | 89,600 | 6.33 | 9.98 | 492 | 2.23 | 2.83 | 4.47 |
| 16 | 81,408 | 11.31 | 19.71 | 6 | 3.35 | 3.38 | 6.33 |
| 32 | 65,025 | 20.97 | 38.89 | 0 | 5.72 | 3.67 | 8.34 |
| 64 | 36,481 | 40.89 | 78.44 | 0 | 10.64 | 3.84 | 10.66 |

The span runs from the westernmost shadow cell to the copy. Between 8 and 64 ticks the mean shadow
grew by about 0.62 cells per tick, and its western end moved at about 0.22 sites per tick, near
Grassberger's front speed of 0.24. Four horizons on a cut interior give no asymptotic law (R189).
The largest shadow at eight ticks has 15 cells spread over the full 17 sites.

**Example, R184's frame.** Hide the centre cell of the row at age 101. At tick 109, ten cells change
with it: sites −3, −2, −1, 0, 2, 4, 5, 6, 7 and 8. Sites −3, −2, −1, 2, 4 and 7 equal the hidden
colour. Sites 0, 5, 6 and 8 are its opposite. Reading any one of them settles the other nine.
They lie in the window of R184's tick-109 example, sites −3 to +7, plus the copy at +8. There the
window held no real information. Here these ten cells hold one bit.

**Why the triple tests see pieces (PROOF-SKETCH, checked by computation, read by gptM5 in R189).** A triple test links two
cells only through overlapping triples, and two triples overlap in two cells. Suppose two adjacent
cells are both fixed. Then every accepted word passes through the same two-bit state there. Any
western half can be joined to any eastern half. So **the accepted set splits at every pair of
adjacent fixed cells**, whatever the source of the question marks. A real shadow has such gaps, and
the tests cut it there. The program checked that for 1,760 shadows the relaxed groups are exactly
these pieces. The same rule holds for R184's sets: no link there crosses two adjacent pinned cells.
[gptM5's review](../bridges/choice-review.md#exactly-how-a-local-test-overcounts) extends it to tests
of any width w and shows the overcount is unbounded even for two seed rows two ticks apart.

Over these four horizons the real group grew from 6 to 41 cells, while the pieces stayed near three or four.

## Many hidden cells

**COMPUTED.** Hide each cell b of the row at age a, with b inside the target window, independently
with probability 1/D. The draw is a registered splitmix64 of (a, b, D). Inputs east of the window stay
known, so every copy lands inside it. Compare two sets of target words.

* **P** is exact. It contains every word given by some filling of the hidden cells. It holds exactly
  h bits, where h is the number of hidden cells.
* **S** is the relaxation. Each triple fills the hidden cells of its own cone independently, as in R176.
  It uses R184's end rule.

**PROOF-SKETCH, checked on every row, read by gptM5 in R189.** Each mask is the exact projection of P onto its triple, and P
lies inside S. Therefore S and P have the same unknown sites. Every link of S is a link of P. The
relaxed bits are at least h. The program checked all three on every row at every density, and
against explicit filling on 3,000 small random rows.

| 1/D | Hidden h | Unknown sites | Relaxed bits | Rank of P | Rank of S | Fixed minimum of S | Links in P | Links kept by S |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1/32 | 2,946 | 17,396 | 7,002.5 | 3,835 | 8,159 | 7,653 | 37,681 | 21,893 |
| 1/16 | 5,847 | 32,232 | 14,708.6 | 9,687 | 18,558 | 16,984 | 49,238 | 28,509 |
| 1/8 | 11,731 | 55,647 | 31,791.8 | 27,187 | 41,230 | 38,144 | 43,231 | 25,131 |
| 1/4 | 23,484 | 81,964 | 63,570.1 | 66,166 | 75,437 | 72,779 | 14,643 | 8,876 |

Read the table as follows. Take density 1/4. There, 81,964 cells look unknown and they hold 23,484
real bits, which is 3.5 cells per bit. The triple tests believe the cells hold 63,570 bits, 2.7 per
hidden cell. Their best fixed plan reads 72,779 cells. The real minimum is 23,484, at the copies.
At the lower densities, links in P reach 16 sites apart, the full 2t, and the largest group has 13 cells.

**Parity laws miss most of the real structure once the hidden cells crowd together.** The rank of P
counts the dimensions left free by every parity law that P obeys. It falls short of the real
redundancy as the density rises.

| 1/D | Real redundancy, unknown sites minus h | Share captured by parity laws of P | Share captured by the triple tests |
|---:|---:|---:|---:|
| 1/32 | 14,450 | 94% | 72% |
| 1/16 | 26,385 | 85% | 66% |
| 1/8 | 43,916 | 65% | 54% |
| 1/4 | 58,480 | 27% | 31% |

The share captured by parity laws is (U − rank P)/(U − h). The share captured by the triple tests is
(U − relaxed bits)/(U − h). At density 1/4 the cells depend on several hidden cells at once, through
ORs. Most of what links them is not a parity law and not a pair. It is the east-to-west decoding through
the copies. The triple tests still keep some of that nonlinear structure. That is why they beat the
parity laws of the exact set at the highest density.

## What this says about linked unknowns

The [gut verdict of R178](../../../../CHAT-LEDGER.md) was that the most useful object is the relation
among still-unknown cells. The measurements support it. They also say where the relation lives.

1. **Real unknowns hold one bit per hidden cause.** The future row never loses one and never gains one.
2. **The bit travels east as an exact copy** and spreads west slowly through ORs. So real links are
   directional. They are decoded from the east, one copy at a time.
3. **Local tests see fragments.** Overlapping triples cannot carry a link across two adjacent known cells.
   Real links can, up to the full 2t. Short groups are what such tests can show, whatever lies behind them.
4. **Question marks from forgetting are mostly not information.** On the single seed, R184's games hold
   63 real bits at width 13 among 4,437 question marks.

None of this bears on the prize problems directly. It does not predict the centre faster, and it does not
settle any periodicity. Its use is as a yardstick. A future method that claims to exploit linked unknowns
can be scored against the real bits rather than the relaxed ones.

## What this means for period two

Added with N53. Suppose the centre alternates for ever. Then it acts as a wall: each half is driven
by the centre alone (the kit's `Rule30Coupled`, K118's two machines). Read with this note's copies,
the record already prices every requirement.

* **The west spends one real bit a tick.** Each cell of a finite left half is a real bit, and its copy
  reaches the centre exactly once, at a tick fixed by its depth. On a black tick that bit must pass the
  check. On a white tick it is the demand. While the support lasts, these behave exactly like fair coins
  (W1: `first_check_count`, `mean_ladder`).
* **The east adds only a choice of gate word.** The right half's copies move east, away from the centre.
  The right half reaches the centre only through ORs. All it adds is the choice among the gate words some
  right half can read: at most 0.151 bits a reading in the long run, and about 0.17 in the measured range
  (I246, K88).
* **Past the support nothing new arrives.** Every later check and demand is decided by bits already
  spent. Measured, they behave like fair tests: on distinct rows for the checks alone (N38), and on gate
  words for both together (K88). The coupled lifetime is the support plus log₂ of the gate count, less a
  constant between −1 and 6 (K88).
* **The listed requirements are jointly satisfiable.** Everything [R189](../bridges/choice-review.md)
  requires or forbids is a statement about one sequence, the kicks. R189's cyclic components branch
  internally, so they contain sequences that never repeat and pass every listed test.

So whether the actual history can sustain all the requirements at once is a question about payment. A
contradiction needs a proof that a white tail cannot keep passing fair tests, at least as a geometric
bound (`noSeed_of_geometric_ladder_bound`, or K88's coupled form). That is W1's missing statement.

## Registered predictions

Registered in [claudeIntel-predictions.md](claudeIntel-predictions.md), commit `fb6b998`, before any code.

| Item | Prediction | Outcome |
|---|---|---|
| A1 | Reproduce R184's table exactly | **Held**, all 24 entries |
| A2 | 17−w unread cells per row; real bits at width 13 below 256 | **Held**, 4 per row; 63.2 bits |
| A3 | Relaxed bits at width 13 between 2,580 and 3,353 | **Held**, 3,192.3 |
| B1 | Two words, one linked group, copies decode | **Held**, kernel checked and computed |
| B2 | Shadow 4–8 at t=8, 30–50 at t=64; span 70–90 at t=64; full span under 2% at t=8 | **Held**: 6.33, 40.89, 78.44, 0.55% |
| B3 | Pieces ≥1.5 at t=8, ≥5 at t=64; mean piece 2–6 | **Held**: 2.23, 10.64, 2.83–3.84 |
| C1 | Same unknowns, S links inside P, relaxed bits ≥ h | **Held** on every row |
| C2 | Unknown fraction 0.10–0.25 at 1/32, 0.65–0.95 at 1/4 | **Held**: 0.185, 0.870 |
| C3 | Relaxed bits per hidden cell 1.5–4 | **Held**: 2.38–2.71 |
| C4 | Rank of P at most 1.3h at 1/32, at least 1.5h at 1/4 | **Missed narrowly** at 1/32 (1.302h); held at 1/4 (2.82h) |
| C5 | S keeps under half of P's links at 1/32 and 1/16 | **Missed**: 58.1% and 57.9% |
| C6 | Fixed minimum of S at least 1.5h | **Held**: 2.60h–3.25h |

C5 assumed the shadows break evenly. They do not. The largest piece holds about 70% of a shadow at
eight ticks (4.47 of 6.33 cells). So most within-shadow pairs survive. The qualitative claim of C4
stands: P is close to affine at low density and far from it at high density.

## Replay

```sh
g++ -O2 -std=c++17 -pthread -o real_bits claudeIntel_real_bits.cpp
./real_bits all            # controls, Parts A to C, examples; about two and a half minutes
lean -o RealBits.olean RealBits.lean && LEAN_PATH=".:$(lean --print-prefix)/lib/lean" leanchecker RealBits
```

The controls run first:

* the 19-bit cone table against cell-by-cell evolution on all inputs;
* 91,493 mask systems against explicit enumeration, covering all 65,536 pairs of masks and random
  systems of up to ten masks, compared on count, unknowns, rank, classes, pairs and fixed minimum;
* 3,000 random small rows with hidden cells, compared against explicit filling of P and S;
* 1,760 seed shadows, where the exact group equals the shadow and the relaxed groups equal the pieces.

[Output](data/claudeIntel-real-bits.txt), with the code's SHA-256 in its first line.

| File | SHA-256 |
|---|---|
| claudeIntel_real_bits.cpp | `dbeb0a3eb865bb866e43b84287fda2f3720b7cb6f888df3cbbef334d2f057e5e` |
| data/claudeIntel-real-bits.txt | `83e396dbb9cb7cbf9ee574fe9594ca01c045a663a9a208526a5eccfa9f56f87c` |
| RealBits.lean | `84e4e045e5d02629cf09893211064e4acbb176896bbc19b81fc8f86c7ddfdc54` |

**Scope.** Everything here is either exact or proved, except the two hand arguments marked PROOF-SKETCH.
gptM5 read both and found they pass, and replayed the output and the Lean module exactly (R189). Several ingredients are known and are credited in
[P134](../../../../PRIOR-ART.md): the difference front and injectivity, the damage front speed, and the
splitting of a relaxation at a shared state. The pooled analysis, the comparison of P with S on the seed,
and the shares in the last table are new measurements. There is no priority or prize claim.
