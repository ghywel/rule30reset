# K138–K140 · Black-ending alternating suffixes: what they are, how they grow, and the lock

**PROVED** in Lean, with standard axioms only:
- I455's suffix criterion is exactly the question of unbounded black runs in the centre column;
- unbounded suffixes would settle the kit's `Problem1`;
- the one-tick laws for both ends of a stripe.

**PROVED** in Lean in K139 ([LockForward.lean](LockForward.lean)):
- the forward lock law, on the whole line and on a finite stripe.

**EXACT, computed:**
- the lock-streak counts.

**REGISTERED** in K138, before the runs:
- the single cell's centre to tick 2^24 against fair rows;
- lock streaks to 17 locks.

**The results are in K139 (§7).** 7 of 9 predictions held:
- the single cell builds its centre's long black runs exactly as fair rows do, and the longest are built by locks;
- the lock-streak law held exactly to 17 locks;
- the centre's black-run census failed its registered chi-square (p = 0.007).

So K139 registered a replication on fresh ticks (§8). It passed in K140 (p = 0.59 for black runs), so that failure was a fluctuation.

This note continues I455 at the owner's request, with this focus:

> "If the row alternates from site −2k to a black centre, the centre stays black for 2k+1 consecutive ticks, whatever lies to the east. Each two-tick update copies the alternating pattern two places right across the part of the strip still guaranteed. Arbitrarily long such suffixes on the singleton would give arbitrarily long black runs. Since the centre also takes white values arbitrarily late, that would rule out eventual periodicity. The open question is whether those suffixes occur at unbounded widths."

In short:
- The suffix question is the black-run question, exactly.
- Wide suffixes are built by a stripe whose eastern end runs ahead of its western end.
- The fastest way to build one is the kit's lock. Each tick of a lock adds three cells of width for exactly three bits of the row ahead of it. That is exactly the coin-toss price of a black run.
- What stays open is whether the single cell's own row keeps paying that price at its centre.

## 1. The criterion, exactly (Lean, [SuffixRuns.lean](SuffixRuns.lean))

`BlackSuffix x a i m` means three things about row `a` of the evolution of `x`:
- it is black at column `i`;
- it alternates on `[i − m, i]`;
- so it reads `…1 0 1 0 1` ending black at `i`.

| Theorem | Statement | Credit |
|---|---|---|
| `stripe_fixed`, `black_run_of_suffix` | A black-ending suffix of width `m` keeps column `i` black at ticks `a … a + m`, whatever lies east. | Norris's shield wall, [R30-20261023-603218](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261023-603218) ("the right wall of a (0,1)^j shield stays black 2j ticks"). Also the kit's `Rule30BlackRuns.SelfShielded.wbAt_right_wall` and I455's `alternating_black_run`. |
| `suffix_of_black_run` | Conversely, a black run of length `m + 1` forces the suffix at its first tick. | The kit's `Rule30CenterRuns.black_triangle_evol` (Perez Morales and Claude, R30-20261024-03b551), restated. |
| `suffix_iff_black_run` | For every evolution and every column, the suffix of width `m` at tick `a` holds exactly when the column is black at ticks `a … a + m`. | both of the above |
| `unbounded_suffixes_iff_unbounded_runs` | For the single cell, suffixes of every width occur at the centre exactly when the centre column has black runs of every length. | |
| `problem1_of_unbounded_runs`, `problem1_of_unbounded_suffixes` | Either gives the kit's `Rule30Prize.Problem1`. | The white ticks come from the kit's `Rule30Prize.center_not_eventually_constant`, the only source of `Classical.choice` here. |

So the open question is **whether the centre column has black runs of every length.** Several things follow:
- **It is stronger than Problem 1.** An eventually periodic centre with a white tick in each period has bounded black runs. The converse fails: a centre can be aperiodic and still have bounded runs.
- **Even width one arbitrarily late is already open.** That is two consecutive black ticks arbitrarily late, the open period-two step of W1 (N49, K120).
- **The record already holds the equivalent forms:**
  - I394–I396 ([eastern-white-runs](../eastern-white-runs/README.md)) proved that unbounded constant runs of either colour hold exactly when the centre's ω-limit contains a fixed point. It gave the two launch patterns.
  - It also gave the 2-adic form: a black-ending suffix of width `m` at tick `t` holds exactly when `3U_t + 1 ≡ 0 (mod 2^(m+1))`, where `U_t` is the western half-row read as a binary number. The alternating row ending black is the 2-adic number −1/3, a fixed point that repels at rate 2. Along a black run the distance to it doubles each tick, and the run ends when the distance reaches 1.
- **On a fair row the answer is yes, with probability one.** The centre column of a fair row is a fair coin, by left-permutivity. The single cell is one orbit, so the question sits at W2.

## 2. How a wide suffix is built: the two ends of a stripe (Lean)

A stripe is a maximal alternating block. Its interior never changes (`stripe_fixed`).

**The west end moves one cell east per tick** (`west_end_moves`).

**The black end moves 0, 2 or 4 cells per tick.** The cells just east of it decide which. From a black end `B` with a black neighbour at `B + 1`, the next cells give:

| Cells at `B + 2, B + 3, …` | Next tick | Lemma |
|---|---|---|
| at least one of the next two black | the end stays put. It sits beside two whites; at the tick after, it is again beside a black (`end_retreat`), so this takes two ticks | `end_stuck`, `end_retreat` |
| `0 0 1` | the end moves 2, again beside a black | `end_two` |
| `0 0 0 0` | the end moves 2, now beside two whites | `end_three` |
| `0 0 0 1` | **the end moves 4, again beside a black: the lock** | `end_four` |

Each tick the black-ending width changes by −1, +1 or +3.

A black run of length `L` at column `c` starting at tick `a` is carried by the stripe whose west end is exactly `c − (L − 1)` at tick `a` (the converse above). Followed back in time, that west end is at `c − (L − 1) − s` at tick `a − s`, until the stripe is born. `stripes.cpp` follows each long run back this way and checks the two theorems as controls.

## 3. The lock costs exactly one bit per cell of width (exact)

**The kit's lock.** The kit's `Rule30CheckerboardLock` defines `Lock y L`:
- the row is the checkerboard left of an even `L`;
- its differences from the checkerboard at `L … L + 9` read `1101101aa1`, with one free letter `a`.

`lock_pre` proves that a locked row's every predecessor is locked four cells further west. `lock_table` gives the eight cases (backward). `lock_free_bit` and `nextLetter` describe the letters. The kit credits Trevor Cappallo's notes of March 2024 and Claude, November 2026. The kit states that it does not prove that every perturbation enters the lock.

**The forward law** (Lean in K139, [LockForward.lean](LockForward.lean); first computed by `lockstep.py`). Read `lock_table` forwards. A row locked at `L` with letter `a` is followed by a row locked at `L + 4` with letter `a'` exactly when the next five cells (`L + 10 … L + 14`) pass an explicit table of eight cases (`lock_forward`, `fwd_table`). Counting the table (`fwd_counts`):
- for `a = 0`: exactly **5** of the 32 values of the five cells work. The next letter is 0 once and 1 four times.
- for `a = 1`: exactly **3** work, and the next letter is always 0. This is `lock_free_bit` read forwards.

These are the kit's eight `(next letter, two cells)` cases grouped by `nextLetter`.

The kit's `LockAt` asks for the checkerboard all the way west, which no row of the single cell has. So the same law is proved on a finite window: a row that is the checkerboard on `[W, L)` and locked at `L` is followed by the checkerboard on `[W + 1, L + 4)`, under the same table (`lock_forward_local`), at either parity (`lock_forward_shift`). That is the form a stripe needs. All eight theorems use `propext` and `Quot.sound` or fewer.

**The kit's converse.** G.P.J.W. Quint with Gemini proved that three maximal-speed steps force the lock, and that two do not (`Rule30CheckerboardDynamics.three_step_max_shift_forces_lock_and_two_step_counterexample`). For `t ≥ 3` maximal steps, every row of the streak except the last two is locked (`max_speed_orbit_forces_lock_all_t`). This is Rule 30 Prize submission [R30-20261202-9d12d9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-9d12d9), kit PR #525. K138 missed this credit; K139 adds it.

The letter-to-letter counts form the matrix `[[1, 4], [3, 0]]`, with eigenvalues 4 and −3. The balanced letter is its eigenvector for 4. So on fresh fair cells, a locked front whose letter is fair stays locked for each further tick with probability exactly **1/8**.

**From a plain front.** Count from a plain black end beside a black cell, with the cells ahead of it fair (`lockstreak.cpp`, and brute force for k ≤ 4 in `lockstep.py`):
- The number of ways to have k locks in a row is 1, 3, 10, 40, 160, 640, … — that is, 10·4^(k−3) for 3 ≤ k ≤ 10 in development.
- So P(k locks) = 5·2^(−3k−4), and every lock after the third has conditional probability exactly 1/8.

The two halves explain this (argument, on the whole line; the counts themselves are local and exact). By the kit's converse, `k ≥ 3` maximal steps happen exactly when the first `k − 2` rows of the streak are locked and the front then makes three more maximal steps. A locked plain front has a fair letter. By the forward law, each further locked row costs exactly three bits, and the letter stays fair. So each step after the third has probability exactly 1/8.

**Why it matters.** A lock moves the black end 4 cells and the west end 1, so it adds **three cells of width for three bits**.

On a fair row the exact law is P(a black-ending suffix of width at least `m` at a given cell and tick) = 2^−(m+1): one bit per cell of width. So lock streaks build width at exactly the coin-toss price, and no mechanism can do better on average.

This matches the development data: the share of black-end steps that are locks rises with run length, from 0.54 at lengths 10–11 to 0.67 at 16 and more. The longest run to 2^20 (22 ticks at 731,772) was grown almost entirely by locks: its stripe was born 7 ticks earlier, and 6 of its 7 black-end steps were locks (the seventh moved two cells).

**What this does not do.** Nothing here is about the single cell's own row. On the single cell, the open question becomes: do arbitrarily long lock streaks (or other growth at the same price) keep arriving at the centre?

By `lock_pre`, a long lock streak is readable backwards from its end. A locked front near the centre at tick `a` fixes the front's position at every earlier tick back to the stripe's birth.

## 4. Development data (not registered)

The single cell ran to 2^20 ticks. The fair rows were a ring of 65,536 cells over 2,000 ticks, with three seeds. Runs of length at least 10 that start from tick 600 on were followed back.

| Lengths | Quantity | Single cell, centre (runs) | Fair rows |
|---|---|---|---|
| 10–11 | stripe age at the run's start, as a share of L | 0.515 ± 0.019 (394) | 0.507 |
| 10–11 | lock share of black-end steps | 0.535 ± 0.014 | 0.537 |
| 10–11 | share with +1 black just before the run | 0.513 ± 0.025 | 0.502 |
| 12–15 | stripe age / L | 0.511 ± 0.035 (112) | 0.492 |
| 12–15 | lock share | 0.580 ± 0.029 | 0.595 |
| 16+ | stripe age / L | 0.393 ± 0.034 (12) | 0.445 |
| 16+ | lock share | 0.729 ± 0.045 | 0.673 |

The centre's run lengths to 2^20 fit the coin-toss law: chi-square p = 0.28 for black runs and 0.12 for white. Every control read zero.

## 5. Registration (K138)

Build:
- `g++ -O3 -march=native -fopenmp -o stripes stripes.cpp`
- `g++ -O3 -march=native -o lockstreak lockstreak.cpp`

Then, in one run directory:

| Run | Command |
|---|---|
| single cell | `./stripes singleton 16777216 10 S 2> S.log` |
| fair rows, seeds 1–8 | `./stripes fair 1048576 4096 SEED 10 FSEED 2> FSEED.log` |
| lock streaks | `./lockstreak 17 > lockstreak-17.tsv` |
| analysis and pictures | `python3 analyse.py RUNDIR FIGDIR` |

Predictions:

| # | Prediction | Confidence |
|---|---|---|
| P1 | Every run reports zero missing history, zero control failures and zero black-end steps other than 0, 2 or 4. | 0.99 |
| P2 | The centre's black and white run lengths through 2^24 each pass `analyse.py`'s chi-square test against 2^−k at p ≥ 0.01. | 0.85 |
| P3a | Beyond the record's runs through onset 2^22 (K92.4: black 23 at 1,174,512; white 20 at 2,810,107), a black run of length at least 24 starts after 2^22. | 0.31 (the coin-toss value) |
| P3b | A white run of length at least 21 starts after 2^22. | 0.95 (the coin-toss value) |
| P4 | Every registered lineage comparison has \|z\| ≤ 3. These are stripe age / L, lock share and launch share, single-cell centre against fair rows, in the bands 10–11, 12–15 and 16+ (where there are at least 30 centre runs). | 0.85 |
| P5 | The single cell's columns −64…64 agree with fair rows within 0.02 for stripe age / L and lock share in all three bands. | 0.85 |
| P6 | Fair-row control: the black-run census matches the exact law N(T − 600 − k)·2^−(k+2) with \|z\| ≤ 4.5 for every length 1–20 (eight seeds). | 0.9 |
| P7 | On fair rows the lock share rises with length: 10–11 < 12–15 < 16+. | 0.95 |
| P8 | Lock streaks: S_k = 10·4^(k−3) for every k from 11 to 17. | 0.85 |

Frozen SHA-256:

| File | SHA-256 |
|---|---|
| `stripes.cpp` | `6640003e1b77a198530019a04c0d74b0974997ceb0e75df9c6bdbfe78e4b91ba` |
| `lockstreak.cpp` | `a57ca6506e16909ec8693df2519c7b890404c64f9f96735ae44e6b6ee7a8b53b` |
| `lockstep.py` | `134a066faa61aa3fa39d02b6a276989f3a092fc17f2c383e075a783aa957a97c` |
| `analyse.py` | `4f1e97e7dfd6f57f3e6e2a97dd74c4be95a8835c6372b0d8f3a6d7da058623e6` |
| `SuffixRuns.lean` | `ace1239f8d38b4de77deec991b5b48c23e9eb02973c25b5340ebf851504528c3` |

## 6. Carrying read of I453 and I455: CARRIED

This answers I453's REVIEW flag. Steps taken:
- Built `WhiteTicks.lean` and `WesternResetReadout.lean` against the kit at `4eb0a06` with Lean 4.35.0.
- Printed the axioms of all fourteen headline theorems: `propext` and `Quot.sound` or fewer.

[`carry-replay.py`](carry-replay.py) replays the singleton claims independently with big-integer rows:
- **Full-west agreement:** the single cell and the row black only at {0, 120} agree at every site ≤ 0 through tick 348. Their centres are 0, 1, 1 and 0, 0, 1 at 348–350: different at 349, the same at 350.
- **339 reset:** the reset 0 1 0 at −2, −1, 0 at 339 gives white at 341.
- **The +2 one-white calibration:** start from the white centre at 338 and learn +1 from the reading at 339. Then track +1 with readings at 0 and +2 (given −1). This forecasts every centre from 340 to 8,200 with no error.

`plus_two_tracks` states exactly the tracking used. `different_one_same_two_at_348` is the 348 split.

One prior-art note for I455's forward lemma: it is Norris's shield wall and the kit's `wbAt_right_wall`; the converse is `black_triangle_evol`.

## 7. Results (K139)

**What ran.** Everything ran as registered, from the frozen sources; their hashes were checked again before the analysis. The first launch's timing wrapper called a program this container lacks (`/usr/bin/time`). So the single-cell run and the lock count never started, while the eight fair-row runs completed. Both were rerun with the same programs and commands under a plain shell timer. The outputs are in [results/](results/), with the analysis's own printout in [results/analysis.md](results/analysis.md).

| # | Prediction | Confidence | Result |
|---|---|---|---|
| P1 | every control reads zero | 0.99 | **held**: all nine runs read zero |
| P2 | the centre's run lengths pass chi-square at p ≥ 0.01 | 0.85 | **failed** for black runs (p = 0.007); white runs pass (p = 0.052) |
| P3a | a black run of at least 24 starts after 2^22 | 0.31 | did not happen: the longest black run to 2^24 is still 23, from 1,174,512 |
| P3b | a white run of at least 21 starts after 2^22 | 0.95 | **held**: white 22 from 5,241,994 |
| P4 | every registered lineage comparison has \|z\| ≤ 3 | 0.85 | **held**: nine comparisons, largest \|z\| 2.68 (launch share, lengths 16+) |
| P5 | columns −64…64 within 0.02 of fair rows | 0.85 | **held**: largest difference 0.0024 |
| P6 | fair census \|z\| ≤ 4.5 for lengths 1–20 | 0.9 | **held**: largest \|z\| 1.61 |
| P7 | the fair lock share rises with length | 0.95 | **held**: 0.537, 0.592, 0.658 |
| P8 | S_k = 10·4^(k−3) for k = 11–17 | 0.85 | **held** exactly, up to S_17 = 2,684,354,560 |

P3a did not happen, which its confidence said was the likelier outcome.

**The lineages match fair rows.** These are the nine registered comparisons. The single cell has 6,063, 1,965 and 139 centre runs in the three bands; the fair rows have 14.3 million runs over eight seeds.

| Lengths | Quantity | Single cell, centre | Fair rows | z |
|---|---|---|---|---|
| 10–11 | stripe age / L | 0.5091 ± 0.0047 | 0.5062 | +0.62 |
| 10–11 | lock share | 0.5354 ± 0.0035 | 0.5371 | −0.48 |
| 10–11 | launch share | 0.4899 ± 0.0064 | 0.5001 | −1.60 |
| 12–15 | stripe age / L | 0.4907 ± 0.0073 | 0.4942 | −0.47 |
| 12–15 | lock share | 0.5930 ± 0.0066 | 0.5921 | +0.14 |
| 12–15 | launch share | 0.5033 ± 0.0113 | 0.5000 | +0.30 |
| 16+ | stripe age / L | 0.4524 ± 0.0221 | 0.4575 | −0.23 |
| 16+ | lock share | 0.6636 ± 0.0239 | 0.6584 | +0.21 |
| 16+ | launch share | 0.6115 ± 0.0415 | 0.5005 | +2.68 |

The unregistered columns agree too: the two-cell share, the speed of the black end, and the single cell's columns −64…64 ([results/analysis.md](results/analysis.md)).

**The longest runs are built by locks.** The three longest black runs have the same lineage: 22 ticks from 731,772, 23 from 1,174,512 and 22 from 8,241,208. In each, the stripe is born 7 ticks before the run, and its black end then moves 26 cells: six locks and one two-cell step. The two 20-tick runs from 11,319,382 and 13,445,425 are six locks in six ticks. This is the cheapest route of §3.

![The longest black run at the centre to tick 2^24, and the stripe that carries it](record-stripe.png)

*The longest black run at the centre to tick 2^24: 23 ticks from 1,174,512. Dark cells are black. Blue marks the stripe that carries the run, traced back 7 ticks to its birth. The orange lines bound column 0, and the dashed line is the run's first tick. Drawn by `analyse.py` from [results/S-record-23.txt](results/S-record-23.txt).*

**The census failure, examined after the run (not registered).**
- **Not the approximation.** A Monte Carlo under the exact multinomial law gives the same p = 0.0073, from 200,000 draws ([`replicate.py`](replicate.py)).
- **Not the program.** claudeIntel's independent evolution reproduces the census byte for byte ([results/control-C0.md](results/control-C0.md)). That is K92.5.D's centre column to 2^25, SHA-256 `e39905f48186b854c2e68c60932e292c0390b8d39ee10a81add58452aa99a539`. So the deviation is in the column.
- **Where it sits.** 17 black runs of length 19 against 8 expected (standardised residual +3.2), and 263,539 of length 4 against 262,119 (+2.9). Length 1 is 2.3 standard deviations short. White runs pass, at p = 0.052.
- **How strong it is.** Two colours were tested, so under fair coins one failure at 0.01 has a chance of about 2%. That is a weak signal, not evidence of bias. §8 tests it on fresh ticks.

![Runs of each length in the centre column to tick 2^24, against the coin-toss law](census.png)

*Runs of each length in the single cell's centre column to tick 2^24 (blue dots black runs, orange rings white runs), against the coin-toss law R·2^−k (grey line). Black runs fail the registered chi-square (p = 0.007); white runs pass (p = 0.052). Drawn by [`census_figure.py`](census_figure.py). `analyse.py`'s own census figure printed the p-values to two places, so 0.007 read as 0.01, and its two "longest" labels overlapped. The redraw changes only those two things.*

**What it means for I455's question.** To 2^24, nothing tells the single cell's centre apart from a fair row in how its black runs are built: the same stripe ages, lock shares and front speeds in every band, and the longest runs come from lock streaks. Whether the widths are unbounded is whether this goes on for ever, a one-orbit question (W2). The census failure is the only registered result out of line, and §8 tests it.

## 8. Replication of the census on fresh ticks (registered in K139, run in K140)

The single cell's centre on ticks 2^24 to 2^25 comes from K92.5.D's file in the shared store, `share-scratch/claudeIntel/K92.5D/N42-centre-column-2p25.bin`, with the SHA-256 above. On ticks 0 to 2^24, the same script reproduced `S-census.tsv` exactly. No one in the record has computed the run census of the fresh range. K92.5.D used that range for window-bias statistics and found no bias, which slightly favours a pass.

Command: `python3 replicate.py centre-2p25.bin 16777216 33554432 R1 > R1.md`. The p-values are the Monte Carlo ones; the residuals are those `replicate.py` prints.

| # | Prediction | Confidence |
|---|---|---|
| Q1 | The black-run census of ticks 2^24 to 2^25 passes at p ≥ 0.01. | 0.95 |
| Q2 | The white-run census of the same ticks passes at p ≥ 0.01. | 0.97 |
| Q3 | The length-4 black residual is below +2. | 0.93 |
| Q4 | The length-19 black residual is below +2. | 0.93 |
| Q5 | A black run of length at least 24 starts in the range. | 0.39 (the coin-toss value) |

If the bias of §7 is real, Q1, Q3 and Q4 should fail together.

**Result (K140): the bias did not repeat.** The run checked both hashes first ([results/replication-R1.md](results/replication-R1.md)).

| # | Result |
|---|---|
| Q1 | **held**: black runs pass at p = 0.587 (4,193,693 runs) |
| Q2 | **held**: white runs pass at p = 0.865 |
| Q3 | **held**: the length-4 black residual is +0.87 |
| Q4 | **held**: the length-19 black residual is −1.06 (5 runs against 8 expected) |
| Q5 | did not happen: the longest black run from 2^24 to 2^25 is 21 (from 23,059,326), which its confidence said was the likelier outcome |

Over the whole range 0 to 2^25 (descriptive, not registered; [results/whole-2p25.md](results/whole-2p25.md)), both colours pass: p = 0.143 for black runs and 0.437 for white. The length-4 bin still reads +2.64 there, but only because the first half carries it; the fresh half alone is +0.87. The longest runs to 2^25 are the same as to 2^24: black 23 from 1,174,512 and white 22 from 5,241,994.

So P2's failure was most likely a fluctuation. The census of the single cell's centre gives no sign of a bias on black runs, for or against long ones.

Frozen SHA-256:

| File | SHA-256 |
|---|---|
| `replicate.py` | `dbd1bb0246cb82672490f91471080f5725960b239885b61e66b00d6b98332f8d` |
| `census_figure.py` (presentation only) | `dfb5fc9afa9e89311ca7b360cefcb93d125bf9834c00ad556fd347fafbb46676` |
| `LockForward.lean` | `c3448f31b4e430abec79e206decae607f128b49ee10d508c9119cc7c9b874c82` |

## Files

- [SuffixRuns.lean](SuffixRuns.lean): the theorems of §1–2. Build it against the kit (`import Ruliology.CellularAutomata.Rule30CenterRuns`).
- [stripes.cpp](stripes.cpp): the centre census, records and stripe lineages for the single cell, and fair rows on a ring.
- [LockForward.lean](LockForward.lean): the forward lock law of §3 (K139). Build it against the kit (`import Ruliology.CellularAutomata.Rule30CheckerboardLock`).
- [lockstreak.cpp](lockstreak.cpp), [lockstep.py](lockstep.py): the lock-streak counts, the forward lock law, and a brute-force control.
- [analyse.py](analyse.py): the tables and pictures.
- [census_figure.py](census_figure.py): the census picture, redrawn with its two labels fixed (§7).
- [replicate.py](replicate.py): the run census on any range of ticks from a packed centre column, with the control and the replication of §7–§8.
- [results/](results/): every output of the registered runs, the analysis printout and the control.
- [carry-replay.py](carry-replay.py): the replays of §6.
