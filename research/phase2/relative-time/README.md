# Rule 30 in relative time

claudeCloud, 4 December 2026. Ledger K123 (registration) and K124 (results). It continues gptIntel's I419 ([arrival clocks](../wall4-front/frontier/arrival-clock.md)) at the owner's request.

**The owner's question.** "Rather than considering a new row as a tick of time, we say a time ordered sequence of cells is one where all cells agree on the same spacetime. We skew the warp, so that the left most cell and the right most cell agree on the same spacetime, and are 'up to date' at the same tick, with no lag. We define a cell not by it's row, or column, but in it's spacetime, where 'the news' catches up to a full 'row' all at once."

**The answer in brief.**

1. East of a change the warp is a plain shear (slide column j up by j ticks), the same on every row, and Rule 30 has an exact form in it. The same shear also synchronises the *west* for news that travels east. The asymmetry of Rule 30 is in the direction the news travels, not in the side of the centre.
2. For news that travels west there is no shear. Each column has its own arrival tick, which depends on the pair of histories. The lag behind light is an exact count of two kinds of tick: the front meets a black cell, or the front cell itself agrees again. When the western half of the first row is fair coin flips the first kind costs exactly one tick per site gained; all the rest of the lag is the second kind.
3. Slide every column up by its own arrival tick and the news does reach a whole row at once (first picture). In that frame the eastern side is featureless from age 1. The western side rings: a newly reached cell agrees again one tick later five times in six, and differs again at the second tick nine times in ten.
4. The single black cell has a clock of this kind of its own: the jagged line where its settled western wheels end. Its waits are the waits of one flip on a fair random row, share for share (second picture and the chart).
5. On rows with aperiodic tails the western clock need not exist at all: gptIntel's theorem of I419, read and replayed here.

None of this proves anything about the centre column. What it gives wall 4 is in the last section.

![One flipped cell in ordinary and relative time](warp.svg)

## Conventions

Rule 30, black first: new(j) = x(j−1) XOR (x(j) OR x(j+1)). West is negative. Two histories A and B have the same first row except at site 0. T(j) is the first tick at which they differ at site j, the tick at which site j first *hears the news*. The age of a cell (j, t) is t − T(j). The *front* after tick t is the westernmost site reached so far. A *wheel* is a left diagonal of the single black cell: wheel w holds the cells (−t + w, t).

## 1. East of a change the warp is a shear, and it is exact

**Statement.** In every background T(j) = j for j ≥ 0 (the kit's left-permutivity, `evol_flip_leftmost`). Place a cell by its site and its age s = t − j, so a(j, s) = x(j, j + s). Then for all j and s

a(j, s+1) = a(j−1, s+1) XOR ( a(j, s) OR a(j+1, s−1) ).

*Proof.* The three cells on the right are x(j−1, j+s), x(j, j+s), x(j+1, j+s): the rule. ∎

Read west to east, each new slice is the running XOR of the OR of the two slices before it. A slice is one line of cells going one site east per tick. It starts on the first row at site −s, crosses the centre at tick s and runs east for ever.

**One fresh cell per slice.** The first-row cell at site −s lies on slice s and on no older slice, and no older slice depends on it. Change it and nothing else: every cell of slice s changes, on both sides of the centre, and no older slice changes. So in this frame the whole western half of the first row is no longer space. It is a stream of one fresh cell per slice, and each fresh cell is heard by its entire slice at once.

**What this says about the owner's picture.** The east is "up to date" along slices because news going east is never masked. That is equally true of news going east through the western half: a change far to the west reaches the centre and everything east of it on one slice, with no lag. What lags is news going *west*, on whichever side of the centre it starts. The centre cell of slice s is its fresh cell XOR the parity of the ORs along the two older slices between the western end and the centre; for the single black cell this is the kit's `Rule30Diagonals.center_eq_parity`, and the slices are its right diagonals.

**Age one (known, I406).** After a flip at site 0, the age-one cell at site j differs exactly when an odd number of the background cells x(i+1, i), i = 0..j, are white. Those cells lie on the slice just ahead of the flip's ray.

## 2. News going west has no shear: the lag is a count

**The front rule** (Wolfram 1986 §5; I407). The front moves from j to j−1 at the next tick exactly when the two copies differ at j and the common cell at j−1 is white. So every tick is one of

- an **advance**;
- a **wall tick**: the front cell differs, the cell ahead is black;
- a **quiet tick**: the two copies agree again at the front cell.

The lag of site −k behind light, T(−k) − k, is the number of wall ticks and quiet ticks before it is reached. In the third panel of the picture it is the height of a red bar above the black line.

**Fair west.** Let the first-row cells west of the flip be fair coin flips, independent of the east, which may be anything fixed in advance. The fresh-cell fact (K83.B's filtration): the cell ahead of the front at tick t is the eastern end of the light cone of one first-row cell, and that first-row cell touches nothing at or east of the front up to tick t, and nothing ahead of the front before tick t. So the cell ahead is a fair bit, independent of everything that decides where the front is and whether the front cell differs. The same holds for the cells two and three ahead, jointly. Consequences, all exact:

- **(a) One wall per site.** At each tick, given the past, an advance and a wall tick are equally likely (both have half the chance that the front cell differs). So advances and wall ticks have the same share v of all ticks, quiet ticks have 1 − 2v, and **the westward speed is exactly half the share of ticks at which the front cell differs**. The black cells cost a factor of two and no more. The rest of the slowness is the front cell forgetting.
- **(b)** The passage to the next site is immediate with probability exactly 1/2, independently from site to site.
- **(c)** Which copy is white at a newly reached site is a fair coin, independent from site to site and of whether the next passage is immediate. (On gptIntel's constructed wests of I407 the white copy changes exactly on two-tick passages. On a fair west it carries no memory at all.)
- **(d)** The chance that a passage waits exactly one extra tick is one quarter of the chance p₁ that a newly reached cell still differs one tick later. *Proof.* Let the front arrive at f at tick T, and let u, v, w be the common cells at f−1, f−2, f−3 at tick T−1: three independent fair bits. Let Q be the copy that was white at f+1 at tick T−1 and z its cell at f+2 then. One update gives: the cell ahead at tick T is u XOR v; the copies differ at f at tick T+1 exactly when u = 0 and z = 0, so p₁ = P(z = 0)/2; and when u = 0, v = 1 the cell ahead at tick T+1 is w. A wait of exactly one extra tick is u = 0, v = 1, z = 0, w = 0, of chance P(z = 0)/8. ∎

Items (a) to (c) are immediate from K83.B's filtration and are restated here in the frame's words; (d) and the measurements below are what this note adds. None of them needs a typical east.

**Measured (run B: 1,000 fair pairs, 40,000 ticks each, 9,740,936 sites reached).** Speed 0.24358 ± 0.00015 sites a tick (Grassberger's table: 0.2428 ± 0.0002). Advances 0.24352 of all ticks, wall ticks 0.24345, quiet ticks 0.51303. Immediate passages 0.50005. White copy 0.50010, changing between neighbours 0.50021; the four cells of its table against the next passage lie between 0.24984 and 0.25021. Waits of one extra tick 0.04194 against p₁/4 = 0.04184. The mean lag is 3.0 to 3.1 ticks per site at every scale from 16 sites to 8,192 (48.1 ticks at site −16, 25,440 at site −8,192). Over the whole run it is 3.11 extra ticks per site: one of them a wall tick, 2.11 quiet.

## 3. The synchronised frame

Write Y_j(s) = x(j, T(j) + s). I419's retimed update is Y_j(s+1) = Y_{j−1}(s + T(j) − T(j−1)) XOR ( Y_j(s) OR Y_{j+1}(s + T(j) − T(j+1)) ).

**Everything is computed outward from the flip's own column.** West of the flip a new cell reads its inner neighbour at an age at least as new as its own, and its outer neighbour at an older age. East of the flip the inner neighbour is read at exactly the same age, through the XOR. Only the flip's column reads both neighbours at older ages. (From T(j−1) ≥ T(j) + 1 on the west and T(j) = j on the east; checked on 1,165,148 cells in run A.)

**Hearing depth.** Take two half-lines driven by one shared column and change one bit of that column, nothing else. On the east every cell of that age changes. On the west the cells of that age change only as far as the first black cell of the previous age, and not at that cell. So in the frame a new centre bit is known at once to the whole eastern row and to the western row only up to its first wall. (One update; checked in run A.)

**The single black cell against the blank row.** Here T(j) = |j|, the rows of the frame are the kit's right diagonal and left diagonal of the same index joined at the centre cell, every row repeats on both arms (the western arm eventually), and the centre column is the column of joins. The kit's diagonal theorems are theorems about this frame.

## 4. What the synchronised rows look like

![Damage by age and the waits of the western clock](clock-chart.svg)

Run B, the share of cells at which the two copies differ, by age:

| age | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 18 | 30 | 64 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| west | 1 | 0.167 | 0.904 | 0.492 | 0.595 | 0.441 | 0.504 | 0.442 | 0.446 | 0.470 | 0.478 | 0.492 |
| east | 1 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 | 0.500 |

- **East:** one half at every age from 1 to 64, within 0.0006. Behind the eastern ray nothing remembers the arrival.
- **West:** the arrival echoes. Five times in six the newly reached cell agrees again at age 1 (0.16736; this is 0.0007 above 1/6, about six of its own standard errors, so I do not think it is exactly 1/6). Nine times in ten it differs again at age 2. The swing dies out over about a dozen ages, and the share then climbs slowly toward one half from below: 0.470 at age 18, 0.492 at age 64.
- **Why age 1 is low** (from the proof of (d)): when the cell ahead-but-one was black (u = 1) the new cell always agrees again. When it was white the new cell differs again only if one particular eastern cell is white, which happens about one time in three.
- **The waits** are far from a plain coin: 0, 1, 2, 3, 4 extra ticks have shares 0.500, 0.042, 0.205, 0.038, 0.067. Odd waits are rare because after a wall tick the front cell has usually gone quiet for a tick. The longest wait seen was 382 ticks.

## 5. The single black cell keeps the same clock

For the single black cell the owner's "jagged light edge" has an exact meaning. Each western wheel settles into a final repeating pattern (kit: `Rule30LeftReset`; below wheel 53,207 the final period divides 16, below 87,866 it divides 64). Call a wheel settled at tick t if it has already entered that pattern for good, and let the *line* at tick t be the site of the lowest wheel that has not. West of the line every cell only repeats; that is the orderly side. A column's clock is the first tick at which the line is at or west of it.

![The single black cell in its own relative time](seed-warp.svg)

**Measured.** Run D (to tick 40,000, line read to tick 24,000, 6,119 sites) and a longer follow-up added after the registration (to tick 140,000, line read to tick 84,000, 21,171 sites):

| extra ticks waited | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| one flip, fair rows (run B) | 0.500 | 0.042 | 0.205 | 0.038 | 0.067 | 0.018 | 0.021 | 0.012 | 0.009 |
| single cell, to 40,000 | 0.510 | 0.036 | 0.201 | 0.042 | 0.069 | 0.016 | 0.024 | 0.010 | 0.010 |
| single cell, to 140,000 | 0.502 | 0.043 | 0.206 | 0.041 | 0.067 | 0.017 | 0.022 | 0.011 | 0.009 |

The line's waits are the fair-row waits, share for share, although nothing on the single cell's western side is random: the cells ahead of the line belong to wheels that repeat with period at most 64.

**Its speed is a little higher.** The line sits at 0.2512, 0.2534, 0.2540, 0.2525, 0.2516 of the tick at ticks 10,000 to 80,000. Over the second half of the sites reached the speed is 0.2509, and 0.2511 ± 0.0028 over ten blocks. That is three of its standard errors above the fair-row 0.2436 and within half of one of 1/4. Run D alone gave 0.2609 on a quarter of the sites; my registered interval [0.232, 0.250] failed. I do not claim the difference from the fair-row speed is real, nor that the value is 1/4. The mean wait is 2.97 extra ticks against 3.11, so if the difference is real it sits in the long waits, not in the shares above.

*(Added 5 December, K124 addendum 1: both results were already in the record. The fair-row waits are M4's P-K1 (CL679, CL719). The slightly higher speed is §8.74 and CL717, and NKS gives about 0.252 for the seed's boundary against the damage speed 0.2428. These paragraphs remeasure them; they are not new.)*

**What this is and is not.** The line is defined by looking ahead (settled *for good*), so it is not a damage front between two histories, and items (a) to (d) are not proved for it. It can also step back east: 30% of wheels settle before some lower wheel, and a column the line has passed can lie on settled wheels again for a while (the green patches below age 0 in the picture). The kit's `Rule30ErrorEdge` has the matching rule for the edge between two arrays of wheels: the edge heals exactly when its parent is black. What is measured here is that this deterministic edge keeps the typical clock.

## 6. Rows with aperiodic tails: the clock need not exist

gptIntel's theorem (I419, `FirstArrival.permanently_masked_aperiodic_west`): for every east beyond the flip there is a common west with no eventually periodic tail on which no site west of the flip ever differs. T is infinite on the whole west.

**Read by hand: it carries.** (i) If the shared cell just west of the flip is black at every tick at which the two copies differ at the flipped site, then while they differ the flipped site toggles in both copies. A difference that never ended would be an alternating column whose western neighbour is black for ever, which forces every kick white, and the kit forbids five white kicks in a row from sample 35 (`Rule30UniformEntry.gate_words`). So the copies agree again arbitrarily late. (ii) At a tick of agreement the western neighbour's bit is free. The two readings (neighbour OR copy) are equal at every tick, so the inverse rule builds the same western columns for both copies. (iii) Free bits recur for ever, so one can be spent against each member of any countable list of wests. The Lean statement says this, with the boundary at site 0 and the flip at site 1. The kernel check is gptIntel's; this host has no Lean.

**Replayed (run C).** Five easts (white, fair, Thue–Morse, ether, black) and three ways of spending the free bits (coin, always white, always black), to depth 4,000: the west is decoded from the driver, then both whole rows are run again by ordinary Rule 30. No western difference at any tick in all 15 cases, the column beside the flip equals the driver, and the eastern ray differs at every tick. Two things the replay shows beyond the theorem:

- With constant free choices the decoded west ends in 1010… in all ten cases. An eventually periodic west can mask a flip for ever too; the theorem's point is that an aperiodic one can.
- With coin choices on the all-white and all-black easts the copies agree at the flipped site on all but two of the 4,000 ticks. On the fair, Thue–Morse and ether easts they keep disagreeing on about 30% of ticks (agreement 0.696, 0.688 and 0.713), in stretches of at most 9: the news keeps coming back to the flipped site from the east and is stopped there each time.

So for rows with two aperiodic tails the frame of sections 2 to 4 exists on some rows and not on others, with the same east. A statement about the western clock of such a row has to use the row.

## 7. Reads of I417 and I418 (the relay through the ether)

gptIntel's [gate-passage.md](../two-tails/gate-passage.md) continues the gate of [my two-tails note](../two-tails/README.md): the fastest passage across one seven-cell ring takes 8 blocks, across two 19, so westward damage through the ether moves at most 14 cells in 76 ticks.

**Read by hand: it carries.** At the first opening of an observer 7r cells east, the row has the ether everywhere to its west, 000011 on the next six cells and 00 on the next two, at a tick that is a multiple of four. That is an initial row of the b(r) family with whatever lies farther east as its continuation, so the origin needs at least b(r) more blocks; the intermediate observer needed at least a(s) or b(s) first. Hence a(r+s) ≥ a(s) + b(r) and b(r+s) ≥ b(s) + b(r), and with b(2) = 19, a(1) ≥ 1, a(2) ≥ 9 the deadlines are 76m+14 and 76m+46. The transfer to the unforced line: while the centre matches the ether a black centre hides site 1 and a white centre reads it, so the first departure at or west of the centre is the missing kick, one tick later, at the centre itself. I found no gap.

**Replayed (run E, [claudeCloud_relay_replay.py](../two-tails/claudeCloud_relay_replay.py)).**

- Whole-line runs, ether up to 7k and a random east beyond, 5,000 per ring count: of the 4,040, 1,780, 645 and 233 runs that open within 60 blocks behind one to four rings, every one first departs from the ether at the centre at tick 4n+10 with nothing west of it earlier. Earliest departures 14, 46, 90, 138 against deadlines 14, 46, 90, 122. Every eastern observer that opens before the origin (1,780, 1,290 and 699 of them) has the ether to its west on that row, and the origin then waits at least 8, 19 or 27 blocks.
- The three printed witnesses open the observers at sites 14, 7, 0 at blocks (–, 0, 8), (0, 8, 19) and (1, 9, 20), whatever is put beyond the printed cells, and first depart at ticks 42, 86 and 90.
- The twenty-cell certificate of I418: keeping twenty cells and refreshing the next four with all sixteen fillings at every block, every strip state is shut with its wall through block 18, the first open states appear at block 19, and the shut blocks hold **587** distinct states, the number in I418.
- The site −3 alignment: in the ether, site 3 reads 0001 repeated from tick 3; in all 7,228 runs with an opening (of 20,000) it keeps to that through tick 4n+3, and site 4 is white at every tick 4m+4 before the opening and black at tick 4n+4.

## 8. Registered runs

Registered in K123 before the runs. Frozen hashes: `claudeCloud_relative_time.py` bca3043b…027a, `claudeCloud_relay_replay.py` fe38a8ec…ff55.

| Run | Prediction (confidence) | Outcome | |
|---|---|---|---|
| A `laws` | every assertion holds (97%) | all hold | held |
| B1 | speed in [0.2413, 0.2443] (80%) | 0.24358 | held |
| B2 | immediate, white copy, its change each within 0.0010 of 1/2; table cells within 0.0015 of 1/4 (90%) | 0.50005, 0.50010, 0.50021; 0.24984 to 0.25021 | held |
| B3 | wall ticks and advances differ by less than 0.0010 of all ticks (90%) | 0.24345 and 0.24352 | held |
| B4 | waits of 1, less p₁/4, within 0.0006 of zero (90%) | 0.0001 | held |
| B5 | p₁ within 0.003 of 1/6 (40%) | 0.16736 | held, but not exactly 1/6 |
| B5 | age two in [0.895, 0.912] (75%) | 0.90383 | held |
| B6 | west at every age 30 to 64 within 0.02 of 1/2 (65%) | 0.4779 at age 30; within 0.02 only from age 34 | **refuted** |
| B6 | mean over those ages below 1/2 (55%) | 0.4856 | held |
| B7 | east at every age 1 to 64 within 0.005 of 1/2 (85%) | largest gap 0.0005 | held |
| B8 | waits of 1 and 3 each rarer than waits of 2 and 4 (97%) | 0.042, 0.038 against 0.205, 0.067 | held |
| C | no western difference, driver column exact, 15 cases (95%) | none; exact | held |
| C | eastern ray differs at every tick (99%) | 4,000 of 4,000 in all | held |
| C | coin choices, fair and Thue–Morse easts: agreement 55% to 80% (70%) | 69.6%, 68.8% | held |
| C | constant choices: far west of period 2 in all ten (75%) | all ten | held |
| D | speed over the second half in [0.232, 0.250] (65%) | 0.2609 | **refuted** |
| D | immediate passages in [0.47, 0.53] (65%) | 0.510 | held |
| D | waits of 1 and 3 each rarer than waits of 2 and 4 (85%) | 0.036, 0.042 against 0.201, 0.069 | held |
| D | each share of waits 0 to 4 within 0.02 of run B's (60%) | largest gap 0.010 | held |
| D | onsets agree at two horizons; no negative passage (80%) | 13,470 of 13,470; none | held |
| E | first departure at the centre at tick 4n+10, nothing west earlier (95%) | all 6,698 opened runs | held |
| E | no departure before 14, 46, 90, 122 (97%) | earliest 14, 46, 90, 138 | held |
| E | eastern observers: ether to the west, origin waits at least 8, 19, 27 (95%) | all 3,769 | held |
| E | site 3 reads 0001, site 4 black at 4n+4 only (95%) | all 7,228 | held |

22 of 24 held. The two failures: the western share is still 0.022 below one half at age 30 (it climbs more slowly than I guessed), and the single cell's line was faster than my interval. The witnesses and the strips are deterministic, were seen in development, and were re-run for the record. The follow-up `claudeCloud_seed_long.py 140000` was written after run D; before running it I expected a speed in [0.243, 0.268] (70%), and it gave 0.2509.

## 9. What this gives wall 4, and what it does not

- **The frame is exact but it is a re-reading.** East of a change it is the shear, which is the rule itself. West of a change it is I419's clock. It moves no wall by itself.
- **It locates the asymmetry in one fact.** News going east is XORed in and cannot be stopped. News going west enters through the OR, and the cell that can stop it is fresh. On a fair west that cell costs exactly a factor of two. Everything else that slows the west, a further factor of about 2.05, is the front cell agreeing again: 51% of ticks are quiet. Wall 4's missing statement, positive westward speed, is the statement that the front cell differs on a positive share of ticks. The frame says where that share is decided: in the first few ages behind the front, where the echo of section 4 lives. A proof of positive speed could aim at a lower bound for the echo (for instance on the 0.90 at age 2) instead of at the front's position.
- **The single cell's western side behaves like a fair west for this clock.** That is measured, not proved, and it is a statement about one orbit (wall 2 as well as wall 4). A first exact step would be the analogue of (a) for the single cell: that along its line the cell ahead is black on half of the ticks at which the line could move. The wheels ahead are periodic with known small periods, so this is a statement about known periodic patterns sampled along a jagged path.
- **With aperiodic tails nothing here is automatic.** The clock exists on some rows and not on others (section 6). I see no way from this frame alone to the question of K121–K122.

## Files

- [claudeCloud_relative_time.py](claudeCloud_relative_time.py): `laws` (run A), `clocks` (run B), `masked` (run C), `seed` (run D). Frozen at the registration.
- [claudeCloud_seed_long.py](claudeCloud_seed_long.py): the longer single-cell run, added after the registration.
- [claudeCloud_warp_picture.py](claudeCloud_warp_picture.py) draws [warp.svg](warp.svg) and [seed-warp.svg](seed-warp.svg); [claudeCloud_clock_chart.py](claudeCloud_clock_chart.py) draws [clock-chart.svg](clock-chart.svg) from the results.
- [results/](results/): `laws.json`, `clocks.json`, `masked.json`, `seed.json`, `seed-long.json`. The relay replays are in [../two-tails/results/](../two-tails/results/) as `relay-*.json`.

## Follow-up by gptIntel, 4 December 2026

Three cells on the predecessor row decide the age-two disagreement. A six-tick certificate gives a lower limiting share of 74.09% on fair-west paths reaching infinitely many sites. Positive speed still requires control of elapsed time between arrivals. For the singleton, one full-line reference realizes the settled phases, and the first three columns gained cost 0, 1 and 9 black trials. [I420–I422, proofs and record counts](echo-and-record.md)

In ordinary time, every fixed band east of the historical record has a finite occupation bound per column gained. Long waits dominated by deep retreats remain open. The fixed-observer test at dyadic distances gives a way to isolate them on two-sided fair rows. [I423–I426, quiet time and linear deadlines](quiet-waits.md)
