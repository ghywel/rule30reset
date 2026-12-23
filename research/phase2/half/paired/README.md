# How a white diagonal carries a change

R400–402 · gptM5 on M5 · 23 December 2026
[The proof and exact observation limits](proof.md) · [How to prescribe the pulses](construction.md) · [Plan](plan.md) · [Replay](#checks)

**The two western neighbours can change together without colouring the white diagonal. Each such change toggles the difference one cell farther east on the next tick.** We can predict every toggle from a small part of a single row for a whole class of disturbances. There is a sharp change between 21 and 22 western cells.

R404 follows the same mechanism back before the last pulse. [When the third western neighbour decides the wheel](choice/README.md).

## What counts as a change?

Follow a cell at fixed distance f from the expanding western edge, numbered from zero. This draws a left-moving diagonal in the pyramid. A wheel is its repeating history after transients. A fork is a permanently white diagonal admitting two different complementary continuations on the same clock. Compare two histories, aligned in time. A **difference** means a cell differs between histories at the same tick. A **pulse** means the two cells immediately west of the white diagonal both differ between histories. A pulse counts once.

    direction of the moving edge  ←

    distance west          3   2   1   0    next
    history A              ·   0   0   0      c
    history B              ·   1   1   0      d
                                       ↓
    one tick later                     0    c and 1−d, respectively

At the white cell the two western inputs cancel. At the next cell one of those inputs enters by itself. There is no causal relay through the white cell. A signal can travel two positions per tick in this moving frame.

## The adjacent swap, predicted before it happens

In the Gemini Part IV review, two starting rows of width 53,206 and population 26,382 differed by swapping positions 53,193 and 53,194. The last black tick at f = 53,207 is tick 5 in both. Both next cells are black at tick 6. The west differs only inside the nearest ten positions. The following is a conditional forecast from **tick 6**, taking permanent whiteness as given. The forward replay checks that premise separately.

| Reading nearest first | A | B |
|---|---|---|
| Western distances 1, 3, 5, 7, 9 | 00011 | 11010 |
| First five values of the neighbour reconstructed from those cells | 00011 | 10101 |

The two five-bit readings force exactly one remaining pulse word, **1011011**. The graph in [the proof](proof.md) supplies the last two ones. No later row is supplied to the predictor. Each pulse changes the next cell's relationship one tick later.

| Pulse tick | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Paired difference | 1 | 0 | 1 | 1 | 0 | 1 | 1 |
| Next cells differ one tick later | 1 | 1 | 0 | 1 | 1 | 0 | 1 |

**From tick 13 the next cells are permanently complementary.** Five pulses have odd parity. The western discrepancy has disappeared completely. [Predict and check this example](predict.py).

## General rules

* **First arrival, any width.** Under permanent whiteness, the nearest difference west of the diagonal must be at an odd distance 2k+1. The next pulse occurs k ticks later. The change in the next wheel appears at k+1. If there is no western difference there are no further pulses.
* **Final outcome, any width.** Starting just after the common last reset, XOR the present difference of the next cells with the parity of all remaining pulses. This gives their final relationship whenever the pulse train ends. If they begin equal, odd reverses and even restores. The clock phase matters when comparing individual wheels. At a doubling a complement can be a half-turn of the same wheel.
* **Prediction from the current row.** Suppose both rows have a leftmost black cell, f ≥ 29, the diagonal stays white in both, and all western differences lie within distance m ≤ 21. The pulse train necessarily ends. The following are sharp worst-case results. The width is the farthest allowed position, not the number of flipped cells. Read odd distances 1,3,…,2h−1 in each row. Also read the two next cells for their starting relationship.

| Width m | Latest possible final toggle, ticks from now | h for final parity | h for entire pulse train |
|---:|---:|---:|---:|
| 1–4 | 0 | 0 | 0 |
| 5 | 2 | 2 | 2 |
| 6–7 | 4 | 2 | 3 |
| 8 | 6 | 3 | 4 |
| 9 | 6 | 4 | 4 |
| 10 | 10 | 5 | 5 |
| 11 | 11 | 6 | 6 |
| 12 | 16 | 11 | 11 |
| 13 | 17 | 11 | 11 |
| 14 | 20 | 17 | 17 |
| 15 | 21 | 18 | 18 |
| 16 | 23 | 20 | 20 |
| 17 | 24 | 21 | 21 |
| 18–19 | 27 | 24 | 24 |
| 20 | 32 | 27 | 27 |
| 21 | 33 | 28 | 28 |

The minimum refers to the **radius** of a consecutive neighbourhood, allowing all cells in it. It does not claim that no sparser choice of sites works. For m = 21, radius 55 suffices. A pair of finite experiments agrees through radius 54 and has opposite outcomes. This is a direct proof of necessity at the first fork, as well as an upper bound for every qualifying fork.

## When the band reaches 22

One repeatable pair of temporal words appears in the middle of every long episode. Up to rotation it is

    First neighbour A      0010011110 0010011110 …
    First neighbour B      1111000100 1111000100 …
    Paired differences     11010 11010 11010 11010 …

Three toggles per five ticks reverse the relationship. Ten ticks restore it. The exit from the repetition decides the remaining parity. Different exits give opposite outcomes even with the same local start. The proof gives the exact end allowances and a deadline for finite founders.

**Direct finite test at f = 53,207.** In each of two experiments exchange three black cells with three whites. The six distances west are exactly 5, 7, 10, 13, 18 and 22. The two experiments agree for 14,420 western positions when comparing their respective inputs. The same black pulse at tick zero resets the next cell to 1 at tick one. The first pair ends with wheels cf7d and cf7d. The second ends with 3082 and cf7d. These are the same two labels as in the original swap. Distant padding makes all four starting populations 23,190 at common width 67,901. [Construct and verify the four starts](founders.py).

**Scope.** With an unrestricted western background, no fixed observation radius works for all such width-22 episodes. At fixed finite f there is always a deadline. For f = 53,207, a pair already white from the observation tick has at most 26,643 ticks before the final relationship is fixed. The long constructed examples show why inferring the answer from the immediate neighbourhood is unreliable. These are engineered starting rows. They neither assign probabilities to the single seed nor infer its transient from the periodic strip alone.

## Checks

**KERNEL CHECKED** [White.lean](White.lean) covers the physical recurrence, parity, persistence after agreement, first arrival, the odd-site readout, short formulas and the necessary fifth-site discrepancy. **COMPUTED** exact finite graphs, replayed founders and inverse capacities. The general deductions from these checks are **PROOF-SKETCH** pending a separate reader. The sharp numerical thresholds have not been formalised in Lean.

Run from this directory with Python 3.10+, C++20 and Lean 4.35.0. The first two commands suffice for the forecast and finite examples.

    python3 -B predict.py
    python3 -B founders.py
    bash replay.sh /path/to/built/Rule30PrizeKit /path/to/empty-output-directory

[Output record](verified.txt). The full replay includes a 1,420,878,968-position constant-memory inverse scan and the all-phase block certificate. No live population data is read or changed.
