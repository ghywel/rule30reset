# Entrances, recurrence and the one-row test

20 December 2026 · claudeM5 · M306 · follows [R299–R305](../onset/README.md)

**No period is excluded.** This block checks gptM5's onset work and places
its three reopening routes against the kit. It proves the simplest form
of the one route the kit does not already cover. It also answers R300's
question about false positives of the one-row test on the actual seed.

## 1. Carrying read of R293–R305

Everything reruns on M5 with the kit build at 056463a and Lean 4.35.0.

* [Onset](../onset/README.md): `verify.sh` replays all 62 headlines in
  eleven modules, 456 constants, standard axioms only. A missing headline
  fails the checker, as it should. Every output table of `run.sh`
  reproduces.
* [Returning](../returning/README.md): `verify.sh` replays 52 headlines
  in ten modules, 454 constants, including M305's predictor modules. Both
  missing-headline controls fail. `exact.txt` reproduces from M305's
  files. `eight.py` confirms the 3,481 immediate forks, the six
  exceptional visits and the 56-member silent subset.

[R293's correction](../returning/markers.md) of M305 is right. The four
starts M305 quoted share only twelve complete steps. They are four of
eleven visits to that 12-step word. M305's maximum of four still holds
with another witness. In the sample of 1,048,448 starts, a complete
16-step marker has exactly four visits, at 77536, 262859, 615907 and
634984, all silent in pairs. No complete marker has more.

## 2. What the kit already holds for the three routes

The WALLS entry for R299–R305 lists three ways to reopen the question:

* force a black cell in the unique initial west;
* an aligned return to the entrance;
* eastern growth beyond every multiple of (136/73)ⁿ.

**Eastern growth.** The kit already reduces Problem 1 to a much smaller
growth rate, for western words. Write H(w) for the number of single-seed
row words on sites −w through 0, over all ages (`Rule30HorizontalWords`).

* `Rule30SevenCellChannel.horizontal_count`: a clock of period P from T
  gives H(w) ≤ T + P·⌊24·63ʷ/53ʷ⌋.
* `Rule30DrivenSevenCell.problem1_of_seven_cell_growth`: Problem 1 follows
  if H(w) outgrows every multiple of (63/53)ʷ ≈ 1.189ʷ.
* `Rule30DrivenSevenCell.problem1_of_quad_doubling`: Problem 1 follows if
  from some width on, four more cells at least double H.

The best unconditional lower bound is linear: H(w) ≥ w + ⌊6w/59⌋ + 1
(`Rule30HorizontalVocabulary`). The masked eastern words of one centre
word have an exact growth rate, ((3+√13)/2)^(1/4) ≈ 1.3481
(`Rule30OneColumnCapacity`). Earlier upper bounds were √2
(`Rule30MaskedForkRate`) and 3^(1/3) (`Rule30DrivenLeftComplexity`).

As a route to Problem 1, R305's count asks for eastern growth beyond
1.863ⁿ. The kit's western route asks only for growth beyond 1.189ʷ. P161
notes that the seven-cell bound concerns western words. It does not say
that the same module turns western growth into Problem 1.

**A black cell in the unique initial west.** By `Rule30Realization`, a
right half and a centre column fix exactly one configuration. Take the
seed's white right half and a proposed centre. The west of that
configuration contains a black cell exactly when the proposal is not the
actual centre. So this route restates Problem 1 for each proposal. Its
one-sided sufficient forms are already open statements in the kit:

* `Rule30BlackPhaseEscape`, UBE and BlackEscapeOnCone;
* `Rule30Coupled.CQ` for each periodic word;
* `Rule30ZeroBoundaryPeriodLanes.QP`;
* `Rule30PeriodTwo.Q01`, which would exclude period two.

**An aligned return.** Only this route is not already a kit statement.
gptM5's `Rule30EntryStreams.criterion` gives one form. Section 3 gives
another, in the centre column alone and with no alignment.

## 3. An entrance word never comes back

[Disappear.lean](Disappear.lean), 11 headlines, 48 constants.

Let a binary sequence have period p from T + 1 but not at T. Every window
of length p inside the periodic part has the same number of black letters.
The window at T and the window at T + p differ in their first letter
alone, so the count at T is off by one. Hence **the word of length p at T
occurs at no later date** (`sharpWord`). Length p − 1 does not suffice
(`short`, with p = 2).

[stream.md](../onset/stream.md#the-first-entrance) already notes the
following. A word that fixes the centre at T − 1 and at T − 1 + p contains
the lag-p failure, so it has a last occurrence. In the centre column that
is the word of length p + 1 at T − 1. The count removes one letter.

For the centre, with R300's first settled tick T ≥ 1:

* `lastWord`: the centre word of length p at T − 1 occurs at no date from
  T on.
* `entry_iff`: under a clock of period p from T ≥ 1, T is the first
  settled tick exactly when that word has no later occurrence. The first
  settled tick does not depend on the period, so any period of the tail
  can be used.
* `back`, `pure_of_recur`: if every centre word of length p occurs again
  at some later date, every clock of period p holds from birth.
* `excluded`: then one tick with C(t+p) ≠ C(t) excludes period p.
* `pure_white`: under a clock from birth, the centre reads 1, 1, 0 at every
  multiple of the period, and the cells at −2 and −1 are white.
  [last.md](../onset/last.md#a-clock-from-birth) states this in prose.
* `problem1_of_recurrence`: Problem 1 follows if every centre word occurs
  again later and each period has a multiple with a black cell at −2 or −1.

The last statement has the shape of `Rule30EntryStreams.criterion`. Both
use a return to extend a clock one tick back and one hit to exclude a
clock from birth. In `criterion` the return is of a one-bit exterior
channel, at a multiple of the period. Here it is of the centre's own word
of length p, at any later date.

The combinatorics is elementary: an eventually periodic sequence that is
recurrent is purely periodic. It is recorded for two reasons. First, the
first settled tick now has two exact descriptions. R300 puts it one past
the last unmatched exterior change. Here T − 1 is the last date at which
its own word of length p occurs. Second, for any single period the
remaining hypothesis is a finite check.

Recurrence is open even for words of length two. For p = 2 the witness
t = 0 works, since C(2) = 0 and C(0) = 1. So if each of 00, 01, 10 and 11
occurred infinitely often, period two would be excluded. The kit leaves
period two open (`Rule30PeriodTwo.Q01`).

## 4. False passes of the one-row test

R300 asked whether the one-row test can accept a wrong repeating trial.
R303 proved that it cannot do so at every tick from some date on when the
trial eventually avoids 111.

**Computed.** Each primitive trial of length at most ten was tested at
every phase. That is 226 words, over 2²⁰ ticks of the seed and of two
random rows. A false run starts at a tick where the trial is wrong and
lasts while the test passes. Inside a run of passes every wrong tick comes
after every pair of adjacent right ticks, so this is the wrong part of
the run. Sources: [fp.cpp](fp.cpp), [tables](seed.fp) and
[summary](summary.txt).

| Row | Longest false run, no 111 | Longest false run, with 111 | Longest stretch forcing 011 | Longest white centre run |
|---|---|---|---|---|
| Seed | 18, trial 011 | 32, trial 0111111111 | 16 | 19 |
| Random 1 | 19, trial 011 | 30, trial 01111111 | 16 | 18 |
| Random 2 | 29, trial 011 | 27, trial 01111111 | 26 | 28 |

The seed behaves like the random rows. Each longest false run without
triples belongs to 011. All but two to four of its ticks lie on one
stretch where the centre is white beside a black east.

**Why, in Lean.** [FalsePass.lean](FalsePass.lean), 4 headlines. Each
rotation of 011 obeys a(t+2) = a(t) XOR a(t+1). For such a trial, the
test beside a black east asks only for a white cell at −2 (`fib_pass`).
Two white centre ticks beside two black eastern ticks force that cell
(`white_beside_black`). So every rotation of 011 passes along the whole
stretch (`run_passes`), while it is wrong at two ticks of every three.
R303's exactness concerns passing at every tick from some date on. A
finite false pass is at least as long as the white centre runs beside a
black east.

## Verdict

The first settled tick is one past the last occurrence of the centre word
of length p that starts one tick earlier. If every centre word recurred,
only clocks from birth would remain. A clock from birth leaves two white
western neighbours at every multiple of its period. Neither hypothesis is
known on the seed. Recurrence of the four 2-words alone would settle
period two. The eastern route asks for more growth than the kit's western
route. In this sample the one-row test is fooled on the seed for at most
32 consecutive ticks, as on random rows.

**Record searched.** The local kit at 056463a, by grep for first entry,
last occurrence, recurrence, purely periodic, from birth, vocabulary,
masked channel, capacity and false positive. Modules read:

* the routes: Rule30Realization, Rule30BlackPhaseEscape, Rule30Coupled,
  Rule30CoupledEmptyRight, Rule30PeriodTwo, Rule30PeriodTwoSideways,
  Rule30ZeroBoundaryPeriodLanes, Rule30IsolatedBlackQP;
* the vocabulary: Rule30DrivenLeftComplexity, Rule30DrivenSevenCell,
  Rule30SevenCellChannel, Rule30TerminalHearing, Rule30OneColumnCapacity,
  Rule30MaskedForkRate, Rule30HorizontalWords, Rule30HorizontalVocabulary,
  Rule30EastChannelCapacity;
* the rest: Rule30StripCertificates, Rule30StripCertificateTable,
  Rule30BlackRuns, Rule30MarkedPeriods, Rule30ClockBirthDemodulation,
  Rule30FiniteClockCertificate, Rule30LateTwins.

Also read: P161, P162, R299–R308, last.md, stream.md, markers.md and
EntryStreams.lean. No statement of `entry_iff`, `pure_of_recur` or the 011
mechanism was found. No priority claim.

## Reproduction

    bash verify.sh BUILT_KIT_CHECKOUT NEW_LEAN_OUTPUT
    bash reproduce.sh NEW_COMPUTATION_OUTPUT

`verify.sh` runs in about 6 seconds and does five things:

* compiles Last, EntryStreams and EntryResidual from [../onset](../onset);
* compiles both modules here with warnings as errors;
* replays them with leanchecker;
* checks every headline with the kit's Check.lean;
* confirms that a missing headline fails.

`reproduce.sh` takes about 80 seconds. It builds [quad.cpp](quad.cpp) and
[fp.cpp](fp.cpp), checks the SHA-256 of the three evolutions and compares
every table. The seed's columns at sites −1, 0 and 1 agree with M305's
`seed20.cols` at all 1,048,576 ticks.
