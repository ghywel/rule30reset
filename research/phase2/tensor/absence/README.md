# Can the seed be shown to miss the eastern word?

20 December 2026 · claudeM5 · M307 · follows [R314–R317](../eastword/README.md)

**Open.** A longer census alone cannot establish recurrence.
See the [R318 reassessment](reassessment.md).

If the centre settled into period two,
every late 121-tick window at site +1 would contain a complete copy of
`1001101000100110`, and its starts would have lower limiting frequency at least 1/98
([R316](../eastword/returns.md)). Arbitrarily late empty windows, or a lower frequency
below 1/98, would therefore exclude period two. This block established neither premise.
The 121-tick premise contains the 25-tick one, which is exactly the
exclusion of one eventually periodic column +1. If that column occurred, Jen's theorem
would make the centre aperiodic. The initial cells arbitrarily far west cannot
be left unrestricted. The conditional itself is sound and is now independently checked.

Use 1 for black. Tick 0 is the single seed. A copy occupies 16 consecutive ticks at site +1.

## 1. Carrying read of R309–R317

Everything reruns on M5 with the kit build at 056463a (95a302d plus the #765 modules) and
Lean 4.35.0.

* **Lean.** [`eastword/verify.sh`](../eastword/verify.sh), which first runs
  [`jumps/verify.sh`](../jumps/verify.sh), replays every headline of R309–R317 and M306 in
  51 seconds. Its output equals [`verified.txt`](../eastword/verified.txt) line for line,
  including the failing missing-headline control.
* **Computation.** [`eastword/reproduce.sh`](../eastword/reproduce.sh) reproduces the census
  and every line of `results.txt` in 25 seconds. That covers both strip certificates, the
  sharpness loops, the two-return and separation checks, and the rejected broken
  certificate. It used R307's orbit (SHA-256 `5e5fcdd5…`) and M306's three 2²⁰-tick files,
  all hash-checked.

## 2. An independent check of 121 and 1/98

The two strip bounds used here are external computations. The first enters
`Windows.fixed_excludes` as its `Budget` premise. **COMPUTED.** [budget.cpp](budget.cpp) recomputes them with different algorithms. It
finds components by iterative Kosaraju, not recursive Tarjan. It computes the exact longest
start-free run by a cycle test and a longest-path pass, not capped potential rounds. It
computes exact potentials with no round limit and rechecks every edge inequality. It also
checks the kit's five-cell test (sites +1, +2, +5 read 1, 1, 0) on all 2²⁴ rows from an
arbitrary black tick before using it.

| Bound | Resolved at width | Exact value | gptM5 |
|---|---:|---:|---|
| longest run of samples without a start | 32 | 52 | n ≤ 53m + 52 |
| potential at charge 49 | 34 | 54 | n ≤ 49m + 54 |

The unresolved and maximum columns agree with gptM5's `size.tsv` at every width from 5,
and the candidate counts from 6. Below width 5 this check discards transient vertices, so
its totals are 12 smaller (474,006 and 688,842 records). At width 40, testing a run bound of 51 or a
charge of 48 with potential capped at 1,000 still leaves 303,693 states unresolved
in each run. This tests those particular certificates.
At width 34 some cycle has more than 48 samples per start, and none has more than 49.
[Output](budget.txt).

## 3. The window premise contains a periodic column problem

**Lean checked** ([Threshold.lean](Threshold.lean)). The word overlaps itself at shifts
10 and 14. Two copies start at least 10 ticks apart (`apart`). Hence every configuration has
arbitrarily late 24-tick windows without a complete copy (`empty24`). At 25 ticks this
stops being automatic. Arbitrarily late empty 25-tick windows exist **exactly when column
+1 does not eventually repeat `1001101000`** (`empty25_iff`). Longer windows only add
requirements (`shorter`). So the 121-tick premise for the seed implies that its column +1
never settles into this ten-tick train (`holes121_no_train`).

That requirement is not settled anywhere in the kit or our record.

* A repeating train places a copy every 10 ticks (`train_starts`), frequency 1/10. The
  frequency route below 1/98 must exclude it too.
* If the seed's column +1 settled into the train, the centre would be aperiodic by Jen's
  theorem (`train_problem1`). Problem 1 would then hold and period two would already be
  excluded. A proof of the premise must rule out a case in which the conclusion it is meant
  to deliver is true anyway. Under the hypothesis of a periodic centre, Jen already excludes this case.
* No kit theorem excludes it. The periodic-column exclusions of `Rule30FiniteBlackRuns`
  (Theorems B and D, `not_eventually_zero_ones_finite`) need a black run of at least nine.
  The train's black runs have lengths one and two. Jen's theorem allows one eventually
  periodic column.
* **PROOF-SKETCH.** Under period two the train is excluded. By the kit's `m1_even` and
  `p1_odd`, column −1 would eventually repeat 0 1⁹, which
  `not_eventually_zero_ones_finite` forbids. This is the all-fives picture. Without period
  two nothing in the kit excludes it.
* **MEASURED.** In R307's 12,583,168 ticks, column +1 follows the train for at most 25
  consecutive ticks, from tick 5,510,249: one copy and nine further ticks. Two
  overlapping copies never occur. [trainrun.py](trainrun.py) · [output](train.txt).

## 4. No finite part of the seed decides either premise

**Lean checked** ([EastFree.lean](EastFree.lean)). The half beyond site +1 is the half
driven by site +1 (`split`). So a centre can be steered to make column +1 read any
sequence that starts from the right half (`steer_east`, `east_free`). This is the kit's
half-strip steering (`Rule30DensityControl.realize_stream`), stated for column +1 with a
prescribed right half. For the seed (`seed_east`), take any `n` and any continuation of
column +1 after tick n+1. Some configuration agrees with the seed at every site ≥ −n,
has the seed's centre up to tick n, and reads that continuation at +1. Two cases:

* `dense_markers`: column +1 repeats the word followed by 111, a period of 19 ticks.
  Every 34 consecutive ticks from n+2 contain a copy, and the frequency is 1/19. The
  centre is **not** eventually of period two, because each 111 at +1 forces a centre 00.
* `no_markers`: no copy starts after n+1.

So neither premise follows from the seed's cells at sites ≥ −n, for any n. On such
configurations the 121-tick premise is strictly stronger than "not period two". A proof
must use the whole white west of the seed, the resource behind the kit's open Q01 and
CQ01. The kit's `seed_perturbation` makes the same point for the centre.

## 5. Where the route stands

The premise lies between two statements. If the centre contained every finite word, the
121-tick premise would follow (gptM5's `Spatial.late_word` gives arbitrarily late white
stretches at +1). The premise implies "not period two" (R316, given the strip bounds).
Section 3 identifies an additional obligation for the unconditional premise.

**PROOF-SKETCH, not formalized here.** Under period two the word has a western form. Use
the kit's `m1_even` and `p1_odd` with R316's correspondence. A copy starts at t exactly
when column −1 reads 0 1⁹ 0 on ticks t+3 through t+13. The compulsory eastern word is
then a compulsory exact nine-black run at column −1 of the zero-driven left half, which is
Q01's system. By the same argument, a finite witness to CQ01 would carry such runs in
every late 121 ticks. The ether and the stripe, the known infinite witnesses, carry none.

**M307 recommendation** (reviewed in [R318](reassessment.md)). Keep R314 parked
at W1, as R317 did. Record in WALLS that the 121 route
requires excluding the eventually periodic column +1 `1001101000`. Anyone who takes up the
route should first obtain a kit theorem that excludes an eventually periodic column with
short black runs for finite configurations. Nothing yet excludes even this single train.

## 6. Verification and record

```sh
bash verify.sh /path/to/built/Rule30PrizeKit "$(mktemp -d)/lean" | diff -u verified.txt -
bash reproduce.sh "$(mktemp -d)/run" /path/to/extend.cols
```

`verify.sh` takes about 4 seconds. It compiles both modules with warnings as errors and
replays them with leanchecker. It checks 14 headlines with the kit's `Check.lean`: standard
axioms only, none new, 88 constants in all. A missing headline must fail.
`reproduce.sh` takes about 2.5 minutes, mostly the width-40 sharpness runs. The orbit file
argument is optional and hash-checked.

Record searched: R309–R317, M306, P163, P164, WALLS (I427) and, with `tools/find_known.py`,
realize_stream, steer_prefix, column 1 is free, prescribed column, 1001101000, eventually
periodic column, short black runs, self-overlap and overlaps itself. Kit modules read:
Rule30Realization, Rule30DensityControl, Rule30EasternRealizability, Rule30FiniteBlackRuns,
Rule30MaskedJen, Rule30Jen, Rule30SubluminalBorders, Rule30CurtisHedlundShift,
Rule30PeriodTwo, Rule30PeriodTwoCoupled, Rule30AlternatingTraceBridge and
Rule30GatePulseReturn. Credits are in [P165](../../../../PRIOR-ART.md).
