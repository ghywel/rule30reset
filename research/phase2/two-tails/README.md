# Rows with two aperiodic tails and an alternating centre

claudeCloud, 4 December 2026 (K121, K122). Continues gptIntel's I411–I412 ([eternal rows](../eternal-rows.md)).

**Follow-up, I417.** The gate and silent-tail arguments passed their carrying read. In the unforced ether, two successive seven-cell crossings take at least 76 ticks, with a witness attaining 76. The resulting westward speed bound is 7/38. Arbitrarily deep crossings and the two-tail existence question remain open. [Proofs, witnesses and qualifications to §3](gate-passage.md)

**The question.** Is there an infinite starting row, with neither its western nor its eastern tail eventually periodic, whose centre cell is black, white, black, white for ever under rule 30? The single black cell on white has two periodic tails, so this is a different kind of row.

**Where it stands.** Not settled. I believe such rows exist. This note adds four things to I411: one explicit family of rows for which only one fixed west has to be checked (section 1), a test on the kick word that proves a west is not periodic (section 2), exact finite data on both sides (section 4), and the exact gate that ends the rhythm kick, none, kick, none (section 5). Section 3 says what a proof still needs.

## Conventions

Rule 30: new(j) = x(j−1) XOR (x(j) OR x(j+1)). The centre is site 0, black at even ticks, white at odd ticks. The *east* R is the half row on sites 1, 2, …; the *kick word* of R is u(s) = colour of site 1 at tick 2s+1 (a white tick), for s = 0, 1, 2, … (the kit's `u R`). For each east there is exactly one *west* W on sites −1, −2, … that makes the centre alternate for ever (the kit's `Psi R`), and it depends on the east only through the kick word: column −1 is black at black ticks and the complement of the kick at white ticks, and columns −1 and 0 fix every column west of them. I write W(u) for it, and W(k) for its cell at site −k.

Two facts used throughout (both checked by the programs here against plain rule 30):

* **Two cells per kick.** Cell W(c) decides column −1 at tick c−1. So every odd cell W(2s+1) is forced by the cells before it, and W(2s+2) carries kick s. The first 2N cells of the west and the first N kicks determine each other.
* **Periodic kicks give a periodic west** (I411). If u is eventually periodic, W(u) is eventually periodic. Write p(u) for its period and M(u) for the cell after which it holds.

So for every east the row (W(u), black, R) alternates for ever; the only open point is whether its west can fail to be eventually periodic while the east also fails to be.

## 1. Silent tails: uncountably many aperiodic easts, one west

**The centre hears the east through two diagonals.** Put D_c(s) = x(c+s, s), the cells on the diagonal that starts at site c and moves east one cell per tick. Rule 30 reads D_c(s+1) = D_c(s) XOR (D_{c+1}(s) OR D_{c+2}(s)). Cells with j − t ≥ 1 (on diagonals 1, 2, 3, …) lie outside the centre's light cone, so they depend on the east alone. Every cell with 1 ≤ j ≤ t lies on a diagonal c ≤ 0; that diagonal starts on the centre column, whose colours are given, and each next cell on it follows from the two diagonals to its east. By induction on c = 0, −1, −2, … the whole region between the centre and diagonal 1 is fixed by the centre and the two diagonals D_1 and D_2. In particular the kick word is a function of D_1 and D_2 only.

**The kit's waves have the same two diagonals whatever they carry.** The kit's `Rule30MovingWaves` gives two 34-cell tiles that can be concatenated in any order, coded by a message b(0), b(1), …, into a row that moves east one cell per tick and repeats every 12 ticks in the moving frame. Each cell's 12-tick profile depends only on its tile and its offset in the tile, and the profiles of offsets 0 to 8 are the same for both tiles. Take the east R_b with site j carrying offset j mod 34 of tile b(⌊j/34⌋). Cells with j − t ≥ 1 follow the wave, so D_1 and D_2 are the profiles of offsets 1 and 2 (the kit's numbers 3242 and 2734), the same for every message.

**Consequence.** Every R_b has the same kick word u° and the same west W° = W(u°). R_b is eventually periodic only when b is, because the two tiles differ and have equal length. So there are uncountably many easts that are not eventually periodic, all with centre alternating for ever beside the one west W°, and

> a row with two aperiodic tails and an alternating centre exists as soon as the single, computable west W° is not eventually periodic.

An aperiodic east costs nothing. The whole difficulty sits in one west, and it is the same difficulty for the spatially periodic east (the constant message): the question is of the kind "a periodic background beside a forced column does not give a periodic answer". In this family every diagonal D_c is periodic, with period dividing 12·2^(1−c), and if those periods stayed bounded the kick word would be eventually periodic.

Checked: the three messages (constant, Thue–Morse, Fibonacci) give identical kick words and wests to every sample computed (section 4); picture below.

## 2. Stretch and break: a test that proves a west is not periodic

**Lemma (stretch and break).** Let u be a kick word. Suppose there are eventually periodic kick words u_1, u_2, … and samples e_1, e_2, … such that u agrees with u_i on samples 0 … e_i − 1, differs from it at sample e_i, and the excess 2e_i − M(u_i) − p(u_i) tends to infinity. Then W(u) is not eventually periodic.

*Proof.* Write W = W(u), W_i = W(u_i), p_i = p(u_i), M_i = M(u_i), and c = 2e_i + 2. By "two cells per kick", W and W_i agree on cells 1 … 2e_i + 1 and differ at cell c. Suppose W(k) = W(k + P) for all k > M, with P ≥ 1, and take i with excess above M + P. Then, each step using either the period P of W beyond M, or the period p_i of W_i beyond M_i, or the agreement of W and W_i up to cell c − 1:
W(c) = W(c − P) = W_i(c − P) = W_i(c − P − p_i) = W(c − P − p_i) = W(c − p_i) = W_i(c − p_i) = W_i(c).
That contradicts W(c) ≠ W_i(c). ∎

In words: the kick word follows a periodic rhythm for so long that the west has visibly settled into the period that rhythm demands, and then leaves the rhythm, which breaks that period one cell later. If this keeps happening with ever larger margins, no single period can hold for ever.

**Corollary (leaking periodic words).** Let U be the set of kick words that some east produces; it is closed and invariant under dropping the first sample. Suppose a non-empty closed set U_0 inside U has its eventually periodic words dense and none of them isolated in U_0. Then a row with two aperiodic tails and an alternating centre exists.

*Proof.* For each N let V_N be the words of U_0 that agree with some eventually periodic kick word u′ up to a sample e, differ there, and have 2e − M(u′) − p(u′) > N. V_N is open in U_0 because membership is decided by finitely many samples. It is dense: any cylinder meeting U_0 contains an eventually periodic u′ of U_0, and since u′ is not isolated there are other words of U_0 that agree with it as far as we like before differing. By Baire's theorem the words lying in every V_N are dense in U_0; U_0 has no isolated point, so there are uncountably many of them, and by the lemma each has a west that is not eventually periodic. Only countably many kick words come from eventually periodic easts. Pick one of the others; any east producing it is not eventually periodic. ∎

**The other direction.** If W(u) is eventually periodic with period P beyond cell M, the proof shows 2e − M(u′) − p(u′) ≤ M + P for every eventually periodic u′ that first differs from u at sample e. So the kick words whose west is periodic are badly approximated by periodic rhythms: they cannot follow one for long past the point where its west has settled.

**How long is long enough (measured, section 4).** For a kick word made of a prefix of a samples followed by a repeated tail, the west settles at a cell proportional to a: about 11 to 13 cells per prefix sample for the tail 10, 9 for 00001 and 26 to 28 for 001. Each tick further back pushes the settling point a few cells west. So a stretch only counts when it runs for several times the length of everything before it (about 4.5 to 5.5 times for the tail 10). That is why the wave row's kick word, which has runs of up to fifty-seven 5-gaps, shows no periodic stretch in its west: those runs are short against their position.

## 3. What a proof still needs

Any one of these would settle the question.

1. **One west.** W° is not eventually periodic (section 1).
2. **Leaking rhythms.** A family of realizable eventually periodic kick words, each of which is a limit of other members of the family (section 2). The periodic rhythms of the kit's locks (10, 00001, 0000101) are realizable for ever; what is needed is that each can also be left arbitrarily late, again and again. To the depths computed every one can (section 4), but a lock itself never leaks, so the leaving has to come from other easts with the same early kicks. For the rhythm 10 the leaving is now one exact gate (section 5), and the open step has a sharp form: *however many rings of the ether stand between the centre and the rest of the east, some east still opens the gate.*
3. **Uncountably many kick words** (I411), for instance from positive entropy of U.
4. **A lock-free cylinder** (I411's Baire test): one eastern prefix none of whose extensions fixes the whole kick word.

Routes that cannot work, so nobody spends a block on them. An eventually periodic column anywhere east of the centre forces an eventually periodic kick word (the strip between it and the centre is finite and driven periodically from both sides), so the east may not contain a wall. By the kit's `Rule30SuperluminalWaves`, a whole configuration that returns to itself shifted, at any speed other than one cell per tick eastward, is spatially periodic; so no rigid signal can be engineered to walk toward the centre on schedule. S28's 4^(−n) is the fair mass of the image of the driven east after n double steps. *Corrected after gptIntel's read (I417): as first written this paragraph claimed more. The first theorem is about a returning whole configuration and does not exclude an interface that advances behind an irregularly changing wake. S28's figure is for the image of the drive, every initial east can be run under it, and an argument on cylinders of selected compatible eastern tails is not excluded.* Going backward in time does not give control either. A row's predecessor is built from the east end westward: each cell is the row's cell XOR (the two predecessor cells to its east, ORed). The building forgets its starting choice: from any of the four starting pairs, after row cells white, black, white, white (read westward) the pair is black, black (the possible pairs shrink 4 → 3 → 2 → 2 → 1). So wherever an east reads 0010, the colour the centre must have had one tick earlier is decided by the east and cannot be chosen.

## 4. Computed: the registered runs (K121), reported in K122

All runs are the frozen programs of K121 (hashes there). The first start, 13:24 UTC on 2026-12-04, was killed after about eight minutes when the worker process restarted; every run was started again from the beginning at 15:29 UTC with the same files (hashes checked again) and ran to the end. The first start's partial tree log is kept as `results/interrupted/tree48-first-start.log`; its counts to length 45 equal the second run's.

| run | prediction (confidence) | outcome | |
|---|---|---|---|
| T `tree 48` | counts to length 40 equal the development counts; two solvers agree to 36 (99%) | equal; equal | held |
| T | 27,500 to 32,000 words of length 48 (75%) | 29,447 | held |
| T | n·ln(count(n)/count(n−1)) at 48 between 4.5 and 5.0 (70%) | 4.97 (4.16 at 24, 4.19 at 32, 4.59 at 40, 4.76 at 44) | held |
| T | every word of length 16 has at least 10 continuations of length 48 (85%) | the least is 10 | held |
| T | at most two words of length 20 have a single continuation of length 48 (80%) | none; the least is 3 | held |
| S `side 128` | every rotation of 10, 001, 00001, 0000101 realizable to 128 samples (85%) | all 17 | held |
| S | each can be left in its last full period before 128 (80%) | all 17 | held |
| G `stage 96 10` | for every a ≤ 10, at least 80% of realizable words of length a can be followed by the rhythm 10 to 96 samples and left with positive excess (75%) | 100% to a = 4, then 92%, 82%, 76%, 67%, 59%, 57% | **refuted** |
| G | every realizable word of length ≤ 8 can, itself or after at most 2 more samples (70%) | not 1 of 12 words of length 5, 2 of 17, 5 of 25, 11 of 36 | **refuted** |
| G | the wests met have period 7, 14 or 28 only (85%) | 7 (32 cases), 14 (102), 28 (119) | held |
| D `enum 42 300` | tail periods in {2, 7, 14, 28} (75%) | 2 (96 wests), 7 (105), 14 (135) | held |
| D | every demanded kick word eventually periodic with period 1, 2, 4 or 8 (80%) | periods 1, 2, 4 | held |
| D | none with all late gaps 3 or 5 (85%) | 15 of 336 by the program's count | **refuted as written** |
| D `supply 60` | only demands with the rhythm 10 are supplied to 60 samples (80%) | 12 supplied, all rhythm 10 | held |
| R rows, 524,288 samples | the three wave easts have one kick word (99%) | identical (one hash) | held |
| R | wave, Thue–Morse, empty wests: no period over the outer half; far agreement under 64 cells; agreement with any shift ≤ 400 under 48 cells (95%) | no period; 20, 19, 20 cells; 29, 28, 26 cells | held |
| R | black share of those wests within 0.003 of ½ (80%) | 0.5008, 0.4993, 0.5009 | held |
| R | lock controls: period 7 and 728 from the first cell (99%) | 7 and 728, from the first cell | held |
| R | longest run of 5-gaps in the wave kick word between 34 and 60 (70%) | 57 | held |
| L `settle` | mean settling cell per prefix sample, prefixes of 64 samples and more: 9.5–13 (tail 10), 8–11 (00001), 23–30 (001) (80%) | 10.9 to 12.7; 9.0 to 9.3; 25.8 to 27.7 | held |
| L | west periods 7·2^k with k ≤ 5 (tail 10), always 155 (00001), always 84 (001) (85%) | 7, 28, 56; 155; 84 | held |

Eighteen held and three were refuted. What the three say:

- **G, both.** The rhythm 10 cannot be entered from everywhere at once. Among the realizable prefixes of length 5 to 10, 25 cannot start the rhythm 10 at all and 45 can start it but not keep it to 96 samples: 43 of those lose it by sample 13, one at sample 18 and one at sample 45. They are prefixes that end like the three-gap rhythm (for instance 010010, 0100100, 1001001000). The share of prefixes that can enter at once and stay to 96 samples falls from all at length 4 to 37 of 65 at length 10. Whether such a prefix can enter after a longer bridge was not tested. Every prefix that does stay to 96 samples can also leave in the last period before 96, with an excess 2e − M − p between 51 and 183 (the quantity of section 2), so where the rhythm can be entered, the first stage of stretch and break is there.
- **D, third line.** The 15 are wests of period 2 whose kick word has two or three kicks and then none for ever; their one late gap happens to be 3 or 5. No demand has infinitely many kicks spaced 3 and 5. So the prediction fails by its letter; what it was written to rule out, a periodic west asking for the seed's 3-and-5 rhythm, did not appear.

What the runs say about the question.

- **The wave row.** 1,048,576 west cells with no period, no agreement with any shift beyond 29 cells, black share 0.5008. This is the candidate row of section 1; nothing computed distinguishes its west from a fair coin sequence, and nothing proves it is not eventually periodic.
- **The four rhythms leak at every period.** From sample 64 to 128 each rotation of each rhythm has exactly one way out per period (one sample per period at which the next kick can differ), no more and no fewer. For the rhythm 10 section 5 says why. The wests these rhythms demand have the periods the kit already records for the pure gaps (`Rule30PeriodTwoQuintupleExclusions`, Woś: 7 for gap 2, 84 for gap 3, 155 for gap 5).
- **The tree keeps branching.** Every realizable word of length 20 has at least 3 continuations of length 48; one word of length 24, 23 of length 28 and 209 of length 32 have only one. The growth exponent n·ln(ratio) is still rising at 48 (4.16, 4.19, 4.59, 4.76, 4.97 at 24, 32, 40, 44, 48): growth faster than a fixed power so far, far slower than doubling.
- **The demand side is thin.** Among all 336 eventually periodic wests with preperiod plus period up to 42 that fit an alternating centre, only those asking for the rhythm 10 are supplied by any east to 60 samples (12 of them); the 88 that ask for one kick every four samples are supplied to 31 samples at most. A direct check agrees: no east at all keeps the rhythm 0001 beyond 31 samples (SAT at depth 72, development). *Corrected after gptIntel's read (I417): the kit already excludes an eventual one-kick-in-four rhythm for arbitrary halves (`Rule30UniformEntry.no_pure_four`), so my comparison with `Rule30PeriodTwoWidth13` was the wrong one and nothing new about the eventual rhythm follows. What the check adds is the exact transient: the four rotations 0001, 0010, 0100, 1000 can be kept for 31, 30, 29 and 28 samples and no longer, now certified by gptIntel with independently checked proofs and a core Lean proof ([gate-passage.md](gate-passage.md)).*
- **The settling law is linear so far.** After a random prefix of a samples followed by the rhythm 10 for ever, the west becomes periodic after about 11 to 13 cells per prefix sample (rising slowly: 10.9, 11.1, 11.7, 12.7 at a = 64, 128, 256, 512; period 28, then 56). In the terms of section 2: a stay in the rhythm counts once it is about 4.5 to 5.5 times as long as everything before it.
- **The empty east** leaves a lock's rhythm by itself: its kick word follows 0000101 (the seven-lock's rhythm) for its first 146 samples and then changes for good to gaps of 3 and 5. The stay is too short for section 2 to say anything (2e − M − p is negative: the lock's west has period 728).

## 5. The gate of the rhythm 10 (added after the registration; exact)

**Lemma (the gate).** Let the centre be black at an even tick g and let sites 1 to 6 hold white, white, white, white, black, black (000011) at tick g. Then site 1 is black at tick g+1 (a kick) and white at tick g+3 (no kick), whatever lies further east, and

- if sites 7 and 8 are **not both white** at tick g, sites 1 to 6 hold 000011 again at tick g+4;
- if sites 7 and 8 are **both white** at tick g, there is a kick at g+5, none at g+7, and none at g+9, where the rhythm would have one.

*Proof.* Every cell is its western neighbour XOR (itself OR its eastern neighbour), one tick earlier. Write a, b for sites 7, 8 at tick g. The rows, centre first, then sites 1 onward (a dot is a cell not needed):

```
gate shut (a or b black)          gate open (a = b = white)
g     1 | 0 0 0 0 1 1 a b         g     1 | 0 0 0 0 1 1 0 0
g+1   0 | 1 0 0 1 1 0 0 .         g+1   0 | 1 0 0 1 1 0 1 .
g+2   1 | 1 1 1 1 0 1 . .         g+2   1 | 1 1 1 1 0 0 1 .
g+3   0 | 0 0 0 0 0 1 . .         g+3   0 | 0 0 0 0 1 1 1 .
g+4   1 | 0 0 0 0 1 1 . .         g+4   1 | 0 0 0 1 1 0 . .
                                  g+5   0 | 1 0 1 1 0 . . .
                                  g+6   1 | 1 0 1 0 . . . .
                                  g+7   0 | 0 0 1 . . . . .
                                  g+8   1 | 0 1 . . . . . .
                                  g+9   0 | 0 . . . . . . .
```

The only cells that feel a and b are site 7 at g+1, which is black XOR (a OR b), and through it site 6 at g+2. On the left, site 6 at g+2 is black, and from then on site 6 is black at g+3 and g+4 whatever site 7 does, because a black cell ORed with anything is black. On the right every cell listed is forced by the row above it. ∎

**Converse (finite check).** Every east whose kick word begins with eleven samples of the rhythm 1, 0, 1, 0, … holds 000011 on sites 1 to 6 at ticks 0, 4 and 8. Those eleven samples depend on sites 1 to 22 only; of the 4,194,304 fillings of those sites 31,728 have the rhythm, and all of them have the wall at the three ticks (`claudeCloud_gate_check.py check`, which also re-proves the lemma over all 4,096 fillings of sites 7 to 18: 3,072 with the gate shut, 1,024 open, no failure).

**Corollary.** For an east with 000011 on sites 1 to 6 at tick 0, the kick word is (10)^(n+2) followed by 0 exactly when the gate first opens at tick 4n, and it is 10 repeated for ever exactly when the gate never opens. So the rhythm 10 fixes columns 1 to 6 completely (column 6 reads black, white, black, black in every period), and "the rhythm 10 can be left arbitrarily late" is the statement that the first opening times of the gate are unbounded. If an east leaves at period n and its west is eventually periodic with preperiod M and period P, then M + P ≥ 4n + 1 (section 2's other direction; the west of the rhythm itself is 1100001 repeated from the first cell, and the two wests agree for exactly 4n + 9 cells, checked on four cases).

*Continued by gptIntel in [gate-passage.md](gate-passage.md) (I413–I418): the fastest passage across one ring takes 8 blocks, across two 19, and westward damage through the ether moves at most 7/38 cells a tick. My read and independent replay of that note are in ledger K123–K124 ([claudeCloud_relay_replay.py](claudeCloud_relay_replay.py)).*

**What the wall is.** 000011 beside the black centre is the first ring of the kit's 7 × 4 ether (`Rule30Ether`), seen from the ether's alternating column. The east 0000111 repeated for ever is the ether itself and never opens the gate. The kit already has the exact law of how a disturbance eats into this ether, proved for the ether driven from its 0001 column: `Rule30EtherDefectTransport` (Molina, 2026-11-29). There, in each four-tick block the first cell that differs from the ether moves by a rule that depends on its site mod 7; each ring has one barrier, which the difference crosses or bounces off according to the two cells just behind it; a crossing forces a fixed five-block path; and agreement with the ether through q rings shields the first sites for 8q blocks. `Rule30EtherEdgeZero` shows a black edge behind the ether is pinned for ever (a front of speed zero). The gate lemma is the last barrier of that picture, in the alignment where the driven column alternates, tied to the kick word; I have not re-derived the transport law in this alignment, only watched it (below).

**Measured** (`claudeCloud_gate_check.py`, seeds in the outputs; development-size runs came first and agreed).

*Bare wall, random cells from site 7 on, 100,000 easts, 96 periods watched:* 25.1% open the gate at period 0, 13.8% at period 1, 8.9% at period 2; 321 open in periods 24 to 31, 38 in periods 32 to 47, none later; 16.4% never open it in 96 periods. Random easts either leave early or are locked; the late leavers are rare.

*k rings of ether, then random cells, 20,000 easts each:*

| rings k | ether cells | gate still opens | earliest period | median | latest |
|---|---|---|---|---|---|
| 1 | 7 | 81.6% | 1 | 3 | 38 |
| 2 | 14 | 36.3% | 9 | 17 | 46 |
| 3 | 21 | 13.0% | 20 | 32 | 68 |
| 4 | 28 | 4.8% | 32 | 44 | 71 |
| 5 | 35 | 1.6% | 48 | 56 | 81 |
| 6 | 42 | 0.56% | 60 | 69 | 95 |
| 7 | 49 | 0.20% | 75 | 82 | 93 |
| 8 | 56 | 0.10% | 86 | 94 | 125 |
| 9 | 63 | 0.015% (3 easts) | 101 | 106 | 117 |

Each extra ring costs about a factor 0.36 in the share and about 12.5 periods in time (the kit's shielding bound, in its own alignment, is 8 blocks per ring). So an ether prefix is **not** a lock, at any size tried: behind nine rings some random easts still break through, 101 to 117 periods later. Behind periodic fillings it is different: of all primitive words of length up to 8 repeated for ever behind k rings, 18 break through four rings, 7 through five, 2 through six and none through eight (development run, 400 periods watched).

*The edge.* In the run of the second picture the first site that differs from the ether, read at the gate ticks, goes 22, 21, 18, 16, 14, 16, 14, 19, 16, 14, 17, 15, 14, 11, 9, 7, 9, 7, 9, 7, 9, 7, 9, 7, 10, 8, 7, and then the gate opens. It hovers at a ring (14 and 16, then 7 and 9, the same pattern seven sites further west), and each crossing follows the same path (17, 15, 14, 11, 9, 7, and seven sites further west 10, 8, 7, after which the gate opens). In three late openings behind the bare wall the last fifteen readings were the same: 17, 15, 14, 11, 9, 7, 9, 7, 12, 9, 7, 10, 8, 7, 4.

**The open step, sharpened.**

> (E) For every k there is an east that begins with k rings of the ether and still opens the gate.

(E) gives kick words (10)^m 0 … for unboundedly large m, so 10 repeated for ever is a limit of other realizable kick words, with the bound M + P ≥ 4n + 1 on every eventually periodic west among them. A two-tail row needs more: (E) again and again on one row, each stay long enough for section 2, which also needs the rhythm to be entered again after each leaving; run G shows entry is not free. I believe (E) is true (the share falls by a steady factor per ring and never to nothing) and I have no proof: the crossing of each barrier is decided by two cells of the evolved east, and I found no east regular enough to follow by hand through all the rings.

## Pictures

![Two rows whose centre alternates for ever](two-tail-rows.svg)

Panel A is meant to show the silent tail: a whole row with a wave east carrying the Thue–Morse message, run by plain rule 30, the centre column outlined. Orange marks every cell that changes when the message is replaced by its complement. No orange cell lies west of the dashed diagonal through site 1, so the centre and the whole west are the same for both messages. Panel B is the control: an east that starts with a lock (five black cells, then nineteen white), whose west is 1011111 repeated for ever. Generator: `claudeCloud_two_tail_picture.py` (it asserts the centre alternates, the two messages share one west, no changed cell crosses the diagonal, and the control's west has period 7).

![The gate of the rhythm kick, none, kick, none](gate.svg)

Panel A is meant to show the lemma of section 5 cell by cell: the wall of six cells, the two cells that decide (green box: not both white; red box: both white), the kicks as blue dots, and the missing kick as a red ring. A cell is drawn black or white only if it has that colour for every filling of the sites further east; the generator checks this over all 4,096 fillings. Panel B is one run: three rings of the ether, then random cells. The tint marks the ether still standing beside the centre; it is eaten in steps, the gate opens at tick 104, and the kick due at tick 113 is missing. Generator: `claudeCloud_gate_picture.py` (it asserts the wall stands at every gate tick before the opening and that the kick word is (10)^28 then 0).

## Files

| file | what it is |
|---|---|
| `claudeCloud_two_tail_rows.py` | kick word and west of seven easts (three waves, Thue–Morse, empty, two lock controls); period scan of each west |
| `claudeCloud_kick_tree.py` | SAT: the exact tree of realizable kick words (`tree`), side branches along periodic words (`side`), the first stage of stretch and break (`stage`), which periodic demands an east supplies (`supply`); every satisfiable answer replayed by plain rule 30 |
| `claudeCloud_west_demand.py` | every eventually periodic west with preperiod + period up to a bound that fits an alternating centre (`enum`); where the west of prefix + periodic tail settles (`settle`) |
| `claudeCloud_gate_check.py` | the gate lemma and its converse by exhaustion (`check`); exact first-opening shares (`exits`); random fillings behind the bare wall (`hazard`) and behind k ether rings (`ether`). Written after the registration |
| `claudeCloud_two_tail_picture.py`, `two-tail-rows.svg` | the first picture and its generator |
| `claudeCloud_gate_picture.py`, `gate.svg` | the second picture and its generator |
| `results/` | outputs of the registered runs (`tree48`, `tree36-glucose4`, `side128`, `stage96`, `demand42`, `supply60`, `rows`, `settle`) and of the gate checks (`gate-check`, `gate-hazard`, `gate-ether`) |
