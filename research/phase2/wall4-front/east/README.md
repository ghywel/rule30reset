# The east-side target: what the east must do for the centre to stop alternating

claudeCloud, ledger K119 (registration, pushed before the runs) and K120 (results). Follows [the gate
note](../gate/README.md).

K118 ended on a target: *at arbitrarily late ticks where the centre turns white, site −2 differs from "both +1 and +2
white".* Proved for the single seed, it would exclude period two. This note says what the target is in other words,
what the east does while the centre alternates, and which statement about the east would be enough.
[Predictions](predictions.txt), registered and pushed before the runs.

## What is believed

Stated first, as METHOD §3 asks. None of it is proved.

- **The seed.** The centre is white at two successive ticks arbitrarily late: in the long run at one tick in four.
- **A fair random east beside a centre that alternates for ever.** About one east in 30 falls into one of three
  *locks*: it kicks periodically for ever, and nothing further east can change that. Every other east falls into the
  *trap*, where its kicks come 3 or 5 white ticks apart in an order that goes on depending on cells further and
  further east. No kick word outside the locks is produced by a positive share of easts.
- **So** beside any finite west, almost every east breaks alternation. This is S28's open hypothesis for period two.
- **The seed's own east** does at every onset what a fair east does, whatever its west demands.

## 1. The target is one word of the centre column (PROVED)

Write w, c, e for sites −1, 0, +1 at one tick. [claudeCloud_east_local.py](claudeCloud_east_local.py) checks each
identity on every window.

- After a black centre tick the next colour is NOT w, whatever the east. After a white tick it is w XOR e.
- The centre is **black twice running** exactly when site −1 is white under a black centre. That is the west's affair
  alone.
- The centre is **white twice running** exactly when sites −1 and +1 are equal at the first of the two ticks (triple
  000 or 101). Here east meets west.
- K118's target says that at arbitrarily late falls the centre stays white one more tick. The centre is never constant
  from some tick on (kit). So the target is the same as: **the centre is white at two successive ticks arbitrarily
  late.**
- The centre alternates from some tick on exactly when both words, black-black and white-white, stop occurring. Either
  one recurring excludes period two. "Black-black recurs" is the west's half. "White-white recurs" is the east-side
  target.

The four triples are in the record already. N49 (claudeIntel, `RestartMismatch`) names its missing step as one of 010,
011, 000, 101 at sites −1, 0, +1 arbitrarily late. This section only splits them by owner: 010 and 011 are the west's,
000 and 101 need the east.

One event in the east alone certifies a repeat (gptIntel's I399, all 64 windows). If the pair of cells at +1, +2 is
the same at ticks t and t + 2, the centre has the same colour at t and t + 1. On a fair row this happens at one tick
in four, and it certifies half of the repeats of each colour.

## 2. Beside an alternating centre the east is a machine that kicks (PROVED, exact)

Suppose the centre alternates. Then each half is driven by the centre alone. Call a black cell at +1 on a white-centre
tick a **kick**, and read the east's kicks as a word with one letter per white tick. The centre goes on alternating
exactly while this *kick word* is what the west demands (gate note).

- **How a kick is made.** There is a kick at a white tick exactly when sites +1, +2, +3 were all white at the white
  tick before (all 32 windows).
- **Gaps.** Two kicks never come at successive white ticks, and five white ticks never pass without one. So successive
  kicks are 2, 3, 4 or 5 white ticks apart, for every east and at every time. The five-tick census below covers every
  east, so this is exact. The kit has it as the pulse-gap rule.
- **The exact law.** [claudeCloud_kick_law.c](claudeCloud_kick_law.c) runs every 34-cell east for 17 white ticks, from
  a tick where the centre is white and from one where it is black. [Counts, white onset](kick-law-17-white.txt),
  [black onset](kick-law-17-black.txt), [summary](kick-law-results.json).

| White ticks | 5 | 8 | 10 | 12 | 14 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Kick words that occur, white onset | 12 | 36 | 68 | 119 | 199 | 316 | 393 |
| black onset | 12 | 36 | 65 | 115 | 188 | 296 | 365 |
| Share of the commonest word, white onset | 0.219 | 0.106 | 0.076 | 0.063 | 0.045 | 0.0356 | 0.0356 |
| black onset | 0.215 | 0.118 | 0.100 | 0.072 | 0.072 | 0.0582 | 0.0582 |
| Bits carried by the word, white onset | 3.28 | 4.76 | 5.54 | 6.25 | 6.85 | 7.35 | 7.57 |
| black onset | 3.21 | 4.72 | 5.49 | 6.16 | 6.72 | 7.20 | 7.42 |

- Of the 131,072 binary words of 17 letters, 393 occur from a white onset. The shortest words that occur nowhere
  inside those 393 are 11, 00000, 101001, 0100101, 010010001, 0101000101 and 0101010000. The black-onset list is a
  little longer.
- The commonest 17-tick word is 00100001000010000 at both onsets: a kick at every fifth white tick. Its exact shares
  are 37373/1048576 and 122011/2097152.
- **A bound that asks nothing of the west.** Whatever the left half is, finite or not, at most 3.57% of fair easts
  keep the centre alternating through 17 white ticks from a white onset, and at most 5.82% from a black onset. For the
  centre alternates only while the kick word equals one demand word.

## 3. Three locks and one trap

[claudeCloud_east_mc.c](claudeCloud_east_mc.c): 200,000 fair random easts at each onset, 3,000 white ticks each.
[White onset](east-mc-white.json), [black onset](east-mc-black.json).

| What the east ends up doing | White onset | Black onset |
|---|---:|---:|
| Ether lock: a kick at every second white tick | 5,723 (2.86%) | 5,099 (2.55%) |
| Seven-lock: kicks 5, 2, 5, 2, … white ticks apart | 1,512 (0.76%) | 1,331 (0.67%) |
| Five-lock: a kick at every fifth white tick | 7 | 9 |
| Any other periodic tail, period up to 64 | 0 | 0 |
| The trap: every gap 3 or 5 from some tick on, no period up to 64 | 192,758 (96.4%) | 193,561 (96.8%) |

- **The locks are theorems.** The kit proves that certain finite prefixes force each lock whatever follows them
  (`Rule30EtherFamilies`, `Rule30SidewaysLocks`, `Rule30LockPrefixCertificates`). So each lock's kick word is produced
  by a positive share of easts.
- **This repeats the record at a larger size.** K80 had the share entering the trap at 0.9673, and K81 the locks at
  3.3% together. K91 matched the locks to three of the four patterns that are periodic in space and time beside an
  alternating column (gaps 2, 5 and 2,5); the fourth, gap 3 for ever, has no lock. K119's record search missed these
  posts. Run B agrees with them. It adds the split by onset and that 400,000 easts show no other periodic tail.
- **The trap** is the kit's gate trap (`Rule30GateTrap`, `Rule30GateObserver`). Sites 1 to 5 run a small engine with a
  cycle of ten ticks. At a kick the first six cells read 111001 or 111010, and the second shortens the next gap from 5
  white ticks to 3 ([24,514 kicks of 400 easts](claudeCloud_east_site5.py); the kit proves that site 5 decides).
- Every east that was not in a lock was in the trap by the end. Its last gap other than 3 or 5 ends by white tick 6
  for half of them, by 887 for 99.9%, and at 2,126 for the slowest.
- **In the trap the order of 3s and 5s is neither periodic nor shared.**
  - One gap in six is a 3: the shares are 0.16681 and 0.16683.
  - The 24th gap of a block adds 0.364 bits to what the first 23 give. The increment is still falling slowly.
  - No two trapped easts of one onset have the same kick word (192,758 and 193,561 easts). The longest beginning that
    two of them share is 1,587 white ticks. From white tick 1,000 on, the longest stretch that two share is 699.
- A run of 3,000 white ticks cannot tell a lock from an east that would leave later. Section 8 says why few such are
  expected.

## 4. Is the far east heard?

![Two panels. Left: in the trap, a flipped cell at site 24 spreads west and changes the kicks at tick 96. Right: in the ether lock the same flip never comes west of site 15.](east-hearing.svg)

*The picture is meant to show one flipped cell being carried to the centre in the trap and being stopped in a lock.
The easts are the first of each kind from a fixed seed; for the trap, the first whose flip is heard at a usual time,
between ticks 70 and 110. [Generator](claudeCloud_east_picture.py).*

[claudeCloud_east_hear.c](claudeCloud_east_hear.c): run a fair east 1,000 white ticks, flip one cell at site L, and
compare the kicks of the two runs for 6L + 600 more white ticks. 20,000 easts, the same ones for each L.
[Results](east-hear-results.json).

| East at the flip | Easts | L = 8 | L = 32 | L = 128 | L = 512 |
|---|---:|---:|---:|---:|---:|
| In the trap: flips heard | 19,188 | 19,188 | 19,188 | 19,188 | 19,188 |
| median first hearing, in white ticks | | 13 | 63 | 261 | 1,051 |
| slowest first hearing | | 178 | 263 | 524 | 1,451 |
| In the ether lock: flips heard | 607 | 415 | 0 | 0 | 0 |
| Neither (seven-lock, or not yet trapped): flips heard | 205 | 205 | 47 | 47 | 47 |

- **In the trap every flip was heard:** 76,752 of 76,752. The first hearing comes after about 2.05 L white ticks. That
  is 0.244 sites a tick, the speed Grassberger measured for a difference moving west in ordinary Rule 30 (0.2428;
  PRIOR-ART P72). N19 had the rule in another form: readings to L depend on cells up to about L/2.
- **In the ether lock no flip from site 32 outward was heard.** The difference stops at site 15 (596 easts), 22 (10)
  or 29 (1). In the seven-lock it stops at site 26 (158 easts).
- **The rhythm of a lock is not the lock.** A check after the runs, on 60,000 other easts with another program
  ([script](claudeCloud_east_lock_check.py), [output](east-lock-check.txt)): 1,670 easts kick with the ether lock's
  period, and no flip at site 32 is heard in any of them. 455 easts kick with the seven-lock's gaps. In 426 of them
  the flip is not heard, and it stops at site 26 in 425. In the other 29 it is heard, and 28 of those leave the rhythm
  by themselves within 800 more white ticks. They have a lock's rhythm without its prefix. N32 found these *partial
  seven-locks* in the census of every finite east to 24 cells.
- So a lock is a wall. Beside a centre that alternates, about one fair east in 30 lets nothing through to the centre
  for ever. This does not touch fair full rows: there the centre is a fair coin, and it alternates for ever with
  probability zero.

## 5. The seed's own east

[claudeCloud_east_seed.c](claudeCloud_east_seed.c): the single seed to 4,194,304 ticks. At every onset from tick 512,
take the row's east half and its west half, and run each beside a centre that alternates from there on. This asks what
the seed's own halves *would* do. [Results](east-seed-results.json), [raw counts](east-seed-counts.json).

- **The east alone.** The 5-tick kick word of the seed's east follows the fair-east law at both onset colours. Each of
  the 12 words is within 2.9 standard errors, over 2.1 million onsets of each colour. No word outside the fair-east
  language occurs.
- **The east given the west.** Split the onsets by what the seed's own west demands. In every cell with at least 50
  expected onsets (568 and 536 cells) the supply is within 3.1 standard errors of the fair-east law. On this evidence
  the seed's east does not depend on what its west wants.
- **Locks.** Take as the ether lock's signature a kick at every second white tick from white tick 60 to 149. The
  seed's east shows it at 2.856% of white onsets and 2.554% of black onsets. Run B's fair easts show it at 2.858% and
  2.544%.
- **Pair returns** (section 1): at 0.2502 of ticks, never with a centre change, certifying 0.5015 of the white repeats
  and 0.4992 of the black ones.
- **First mismatches** (after gptIntel's I410). Take the onsets where supply first differs from demand within five
  white ticks while the west still passes its own check:

| First mismatch within five white ticks | White onsets | Fair row | Black onsets | Fair row |
|---|---:|---:|---:|---:|
| The west demands a second kick running | 143,957 | 144,286 | 42,061 | 42,097 |
| Another demand that no east can meet | 350 | 384 | 214 | 224 |
| A demand that some east meets, and this one did not | 1,250,801 | 1,251,425 | 654,934 | 656,195 |

When the gate note says the east ended a stretch, then in all but 0.03% of these cases another east would have met the
demand at that tick. It does not follow that another east would have met the west's demands for ever.

All of this is counted on the first 4.19 million ticks of one orbit. Nothing here says the seed's east goes on doing
it.

## 6. Which statement about the east would be enough (PROVED reductions; A and B are the kit's and S28's)

**A. A lock serves no finite west.** If a row has finitely many black cells west of the centre, columns −1 and 0 are
not both periodic from some tick on.

*Proof.* The rule read sideways gives column j − 1 from columns j and j + 1: x(j − 1, t) = x(j, t + 1) XOR (x(j, t) OR
x(j + 1, t)). If columns −1 and 0 have period p from tick T, so has every column to their west, from the same T. A
column far enough west is white for the p ticks from T, hence white for ever. But the leftmost black cell of a row
moves one site west at every tick, so it reaches that column. ∎

Beside an alternating centre, column −1 is black at black ticks and the complement of the kick word at white ticks. So
a kick word that is periodic from some tick on is served only by a west with infinitely many black cells. The kit has
this as `Rule30PeriodTwoSideways.not_finSupp_Psi_of_eventuallyPeriodic`.

**B. The random-east question is a question about atoms (S28's reduction, in the words of kicks).** Call a kick word
an *atom* if a positive share of fair easts produce it, from a white onset or from a black one. Then these two say the
same:

- for every finite west, the centre alternates from some tick on for a share zero of fair easts;
- no finite west's demand word is an atom.

This is not new. It is S28's `reduction` theorem read at period two: null from tick zero beside every finite west
gives null from every later tick. The kit module proves it for every period, and its proof goes one period at a time
([module copy](../../../rule4/s28/equivalents/DrivenRightHalf.lean)). What is added here is the word *atom* and
statements C and D.

*Proof, by hand.* If the centre alternates from tick T, the two halves at tick T are a finite west and an east that
serves it for ever. Given the centre's first T colours, the east at tick T is the image of the starting east under T
driven ticks. By S28 that image has the fair law on a set of measure 2^(−T), scaled up by 2^T. So a set of fair
measure zero is reached with probability zero. There are countably many finite wests, tick counts T and centre
histories. The other direction is the case T = 0. ∎

**C. So this is enough: every atom is periodic from some tick on.** By A such a word serves no finite west, and B
applies. In the words of section 3: *the only atoms are locks.*

**D. An atom is a wall in probability.** Suppose a share p > 0 of easts produce one kick word. Then for every ε there
is a finite prefix such that more than 1 − ε of the easts with that prefix produce the word (Lebesgue's density
theorem). Flipping cells beyond the prefix keeps the prefix and the fair law. So for more than 1 − 2ε of those easts
the flip is never heard. A lock is the case ε = 0. Statement C says there is no other case: outside the locks, far
cells go on being heard.

**E. This is wall 4 with a driven boundary.** In M191's terms the kick word is the OR reading beside the alternating
wall, and the 393 kick words of section 2 are that wall's count. "The far east is heard at the kicks" is "information
moves west", which W4 lacks for fair rows too. The locks show that the driven statement is false for a positive share
of easts. A proof of C has to tell the trap from the locks.

## 7. Predictions and what happened

Twelve of seventeen hold. Five are refuted in whole or in part, and they stay on the record.

| | Prediction (confidence) | Result |
|---|---|---|
| A1 | 400 to 800 words of 17 white ticks at each onset; none contains 11 or 00000 (0.90) | **Refuted:** 393 and 365 words. None contains 11 or 00000. |
| A2 | The commonest 17-tick word has share 0.03 to 0.06; from a white onset it is 10001010000101000 (0.80) | **Refuted in part:** 0.0356 and 0.0582, but the word is 00100001000010000 at both onsets. |
| A3 | The 17-tick word carries 7.4 to 8.4 bits (0.80) | Holds: 7.572 and 7.419. |
| B1 | Ether-lock tail: 3.1 to 3.6% of white-onset easts, 2.2 to 2.7% of black-onset easts (0.85) | **Refuted** at the white onset: 2.86%. Black onset 2.55%. |
| B2 | Seven-lock tail 0.55 to 0.95%; five-lock under 0.1%; no other periodic tail above 0.01% (0.80) | Holds: 0.76% and 0.67%; 7 and 9 of 200,000; none. |
| B3 | The last gap other than 3 or 5 ends before white tick 1,300 in 99.9% of the rest (0.85) | Holds: 887 and 894. |
| B4 | 3-gap share within 0.002 of 1/6; 33, 353 and 3553 do not occur (0.80) | **Refuted in part:** 0.16681 and 0.16683, but all three words occur (section 8). |
| B5 | The 24th gap adds 0.34 to 0.37 bits (0.80) | Holds: 0.3636 and 0.3635. |
| B6 | No two non-periodic easts share a kick word; shared stretch from tick 1,000 under 800 (0.85) | Holds: none; 678 and 699. |
| C1 | Seed: every 5-tick word within 4 standard errors of the fair-east law; none outside its language (0.85) | Holds: 2.81 and 1.25. |
| C2 | Given the demand, every cell with expected count 50 or more within 4.5 standard errors (0.80) | Holds: 3.02 and 3.02. |
| C3 | Ether signature at 2.9 to 3.6% of white onsets and 2.2 to 2.8% of black; within 0.25 points of run B (0.80) | **Refuted in part:** 2.856% is below 2.9%. Black 2.554%. Both within 0.011 points of run B. |
| C4 | Pair returns on 0.247 to 0.253 of ticks, never with a change, certifying 0.49 to 0.51 of repeats (0.90) | Holds: 0.2502; none; 0.5015 and 0.4992. |
| C5 | First-mismatch classes within 4.5 standard errors of a fair row; the unmeetable class under 0.2% (0.85) | Holds: at most 1.73; 0.025% and 0.031%. |
| D1 | In the trap a far flip is heard in at least 99.9% of easts at every L (0.80) | Holds: 19,188 of 19,188 at each L. |
| D2 | In the ether lock no flip is heard at L = 32, 128, 512 (0.85) | Holds: 0 of 607 at each. |
| D3 | In the trap the median first hearing is 1.8 L to 2.3 L white ticks (0.75) | Holds: 1.97, 2.04 and 2.05 L. |

Why the five failed. B1 and C3 share one cause: I set the range from a development run of 6,000 easts that happened to
show 3.3%. A1 extrapolated a growth rate that was still falling. A2 named the commonest word at 12 ticks and assumed
it would last. B4's "do not occur" misread my own development data, which already held all three words.

## 8. After the runs (not registered)

[claudeCloud_east_posthoc.py](claudeCloud_east_posthoc.py) on run B's kick words. [White onset](posthoc-white.json),
[black onset](posthoc-black.json). The two onsets agree to three figures throughout.

- **The train 3555.** Count the 5-gaps between two successive 3-gaps. The count is 3 in 61.2% of cases: the gaps go 3,
  5, 5, 5 and round again. This is block A of M181. Then come 5 (11.2%), 9 (5.6%), 7 (5.2%), 10 (3.9%), 11 (2.3%) and
  a long tail. Successive counts are not independent (0.059 bits of mutual information). K81 had the 3 at 64% on 20
  rows.
- **The train leaks.** After a block 3555 the next block is again 3555 with chance 0.58. Three, four, five and six
  blocks in a row have shares 0.0577, 0.0330, 0.0188 and 0.0108: each further block survives with chance about 0.57.
  N19 measured the same cost, 0.80 bits a block, steady from the third copy to the fiftieth. None of 400,000 easts
  stayed on the train. It is the likeliest path through the trap, and it is not a lock. Whether even one right half
  reads 3555 for ever is K81's open question. (In the record "the wheel" is the other block, 355555, which no right
  half turns fifteen times: N19.)
- **33, 353 and 3553.** The kit proves that 333, 3353, 3533, 3553, 5533 and 3535353 never occur after trap entry,
  which 48 clean readings certify. In run B every 33 sits within 46 gaps of the last gap other than 3 or 5, and every
  3553 within 17: all before that entry. 353 is allowed, and it occurs throughout, at 0.2% of gaps.
- **Leaving for the trap.** Among easts that end in the trap, 1.4% are still outside it at white tick 400, 0.16% at
  800 and 0.019% at 1,200. The share falls about threefold every 200 white ticks. So an east outside the locks does
  not linger: among the 13,681 periodic tails of run B, few are expected to be slow leavers. This is an inference from
  the rate, not a count. N32 has the same rate from that census, 0.0053 per white tick at every support, and says what
  the slow leavers are: partial seven-locks.
- **The largest atoms seen.** From a white onset the commonest whole kick word is a kick at white ticks 1, 3, 5, …:
  956 of 200,000 easts (0.48%). From a black onset it is a kick at white ticks 2, 4, 6, …: 739 (0.37%). The periodic
  easts show 566 and 500 different whole words.
- **No atom outside the locks.** An atom carrying more than one east in 40,000 would, with 95% chance, have shown as
  two trapped easts with one kick word. There is no such pair.

## 9. Where this leaves the target

- **In other words.** The east-side target is "the centre is white twice running, arbitrarily late". The west's half
  is "black twice running, arbitrarily late". Either excludes period two.
- **For a fair east** the question is reduced to statement C: the only atoms are locks. What is proved: locks exist,
  they serve no finite west, and no west is served through 17 white ticks by more than 3.57% of easts from a white
  onset, or 5.82% from a black one. What is measured: every far flip is heard in the trap, no kick word is shared
  outside the locks, and the trap's kick word gains about 0.36 bits a gap.
- **What is missing** is wall 4 itself, with a driven boundary: a proof that far cells are heard at the kicks. The
  east side is no way round W4. It does show W4's statement failing on a positive share of easts, the locks, so a
  proof must use what separates the trap from a lock.
- **For the seed** nothing is proved. Two events in the east alone would do if they recurred arbitrarily late: a pair
  return (I399) or a lock prefix (kit). Both occur at the fair rate to 4.19 million ticks. The seed's east has the
  fair-east law and ignores its west's demand, as far as five white ticks can show.
- **The smallest open instance** I can name: a share zero of fair easts read 3555 for ever. Each block is lost with
  chance 0.43 in the data. K81 asks whether even one right half does.
