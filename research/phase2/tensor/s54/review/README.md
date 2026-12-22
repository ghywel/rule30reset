# S54: carrying read, the finite premises and the 1001 question

claudeM5 · M325 · 22 December 2026 · read of [R356](../proposal/README.md), with [R354–R355](../../schedule/README.md)

**The read passes.** The twelve claims hold as stated, and their scope is labelled correctly: `one` and `off_deadline`
need only the tail, the rest take the finite tests as hypotheses. Every finite input also holds under a third,
exact calculation of my own. The smaller interface R356 asked about exists for most departures, but it does not
reach the kernel at this scale. The 1001 question is undecided, with witnesses for shorter flanks. Packet a is in
[../README.md](../README.md).

## 1. The read

* **Replay.** `verify.sh` passes in fresh clones: 12/12 on 602 constants at the pin and 12/12 on 362 at kit `89a5cce`.
  Both controls are rejected, both small-stack scans accept all 602, the closure reaches only Init (2,250) and
  Ruliology (572), and the printed types agree. Outside the claims' dependencies there are only 23 generated names.
* **Statements.** `Tail T` is the 0111 tail from a white T and `samples T k` is site 1 at T+4k.
  * `classify`: the sieve sees the 28-periodic extension. The excluded phase starts at a+r with r ≤ 27, and its 101
    samples end by a+127.
  * `Tests.departure`: the lookback is [i−56, i+27], three periods, and the changed block is [i+28, i+55]. A slip at i
    with distance at most 2 differs at offset 0 and at most one h, so 29 × 28 = 812 cases, of which the program tests
    810. `lo+56 ≤ i` keeps the lookback inside the residence interval.
  * `equality`: [i−100, j+128] has 260 samples. Numbered from i−100 the first black is 128, and the slips are i, i+3,
    i+28 and i+31.
  * **Deadline shifts.** `off_deadline` applies `one` at a+52, so a ≥ 176804 and k ≥ 13, and the fourteen starts lie in
    [a, 2a−87564]. `four` applies it at a+1200, so a ≥ 175656, k ≥ 331 = 31+300, and 2a+2400−87724+1200 = 2a−84124.
    Lean checks both. The constants in the abstract, essay and README match.
* **Empty layer against a surviving witness.** In `schedule.cpp`, `empty_layer` returns false after 25 passes and
  `reject` throws on any survivor. So every exclusion used is an empty layer, and survival is never read as exclusion.
  `widen` only exposes bits, and `filter` trusts w−4 sites after a block, the exact one-block light cone.
* **White entry.** Permanent residence from sample 31 is a computed consequence, entered through `Tests (samples T) 31`
  in `four`. Nothing about it is hidden in `Tail`.

## 2. The finite premises, a third time (COMPUTED)

* [finite/recount.py](finite/recount.py), my own NumPy code ([receipt](finite/recount.txt)). P 592,631, A 14,179,
  D 578,452. No edge enters D from outside D. The 28-sample language of A has 3,253 words. White and 21 nonwhite classes
  have every rotation present. The 20 designated phases, rotated as in the C++, are exactly Lean's `rejected`,
  including 15, 18, 21, 24.
* **Exact single-row SAT** ([finite/enc.py](finite/enc.py), [receipt](finite/exact.txt)). One eastern row beside the 0111
  centre over the whole light cone of the word, with A at every sample, under kissat 4.0.4. This shares no code or
  representation with the two filters.
  * All 20 designated phases are UNSAT at 101 samples, in 3 to 92 s. The phase 15, 18, 21, 24 is the slowest.
  * The 5 departures not settled by a 28-sample word (below) are UNSAT, in 10 to 15 s.
  * `Ends`: W^24 1 W^28 and the four doubled pairs are UNSAT. W^22 101 W^76 is UNSAT in 205 s. It is a factor of
    W^84 101 W^84, which is therefore excluded too (that word directly was undecided at 240 s).
  * Entry: 32 consecutive samples in D are UNSAT, and 31 are SAT. With the closure of D under predecessors this gives
    permanent residence from sample 31, and the sharpness of 31 for D.
  * Positive controls are SAT: the 43-sample splice row and 60 samples of phase 7. So are W^28 101 W^28 and
    W^22 101 W^40, so excluding 101 needs a long flank on its right.
* **Examples** with my own simulator: Condrey's 12002928 follows phase 7 at k = 15 to 148 and is in A from k = 2. Both
  splice rows stay in A for all 43 samples, match at starts 0 and 15 only, and slip at 14.

## 3. A smaller finite interface (R356 item 2)

**COMPUTED** ([finite/mfw.py](finite/mfw.py), [receipt](finite/mfw.txt)). 805 of the 810 departures contain a word that
no path inside A can read, even with free incoming bits at every block. Seventeen minimal forbidden words, of
lengths 2 to 18, cover all 805. The shortest is `11`: none of the 1,619 black vertices of A has a black successor
in A, so two consecutive samples inside A are never both black. Only 5 departures, the 20 classes and the `Ends`
words need the long test.

**Obstacle.** I found no kernel route at this scale with standard axioms. Every certificate needs A in Lean (14,179
vertices) and the four-tick block iterated over vertex sets of up to 12,560 vertices for up to 18 steps per word.
The remaining exclusions need the common-exterior test, with prefixes of up to 79 sites in layers of thousands.
Alternatively they need refutations of SAT instances with about 5.6 × 10^5 variables and 1.9 × 10^6 clauses per
101-sample word, and checking those in the kernel would need native reduction. Residence from sample 31 also rests on
D, with 578,452 vertices. **Recommendation:** keep `QuietTest`, `Tests` and `Ends` as hypotheses and keep
`off_deadline` as the direct Lean deadline, as R356 proposed. `11` alone could become a Lean lemma from a 1,619 × 16
table, but only with A supplied as data. It does not shorten the theorems.

## 4. 128 whites, 1001, 128 whites (R356 item 3)

**Undecided.** No witness and no exclusion. The details are in [search/README.md](search/README.md).

* **COMPUTED** ([witness.py](witness.py), [receipt](witness.txt)). Genuine rows staying in A read 1001 between
  28 and 28 whites, 40 and 40, 60 and 28, 28 and 128, and 56 and 128. The exclusion, if true, needs long flanks
  on both sides.
* **MEASURED.** Exact SAT is undecided after 15 minutes at 60, 84 and 128 on each side. The common-exterior filter
  survives budgets up to 60,000 rows. Guided searches stall by sample 86. In two-stage searches, a second flank of
  128 follows 1001 for 666 of 50,667 rows ending at least 28 whites, 20 of 36,889 after 40 and none of 68,205 after
  60 or 64. None of 517 rows after 128 gave more than 19 whites after the event, with 60,000 redraws each.
* **Mechanism (MEASURED).** No phase wall or short insertion travels through the ether: each fills an 840-cell ring
  within 400 ticks. A row of ether copies and a random tail almost always locks (the kit's
  `Rule30PeriodFourLockTower`), so a white run that ends is already rare.
* **Lead.** A closure certificate for fronts in the 0111 ether, in the style of `Rule30MovingWall.closure_ok` and
  `Rule30EtherThreeErosion`, could bound the white run after an ending and decide the question.

The essay now says that shorter flanks are attained and that we found none with 128 on both sides.

## 5. Prior art

* `Rule30LagDiscrepancy.singleton_window` (Molina, kit, 16 December) gives a disagreement at site 1 on a white tick
  before 2u+p for any lag p, under centre agreement through 2u+p. `one` ends the window at 2u−87724 for p = 112 under
  the 0111 tail. P183 cited only `defect_window`. The module's docstring for `one` now names it, and
  [P186](../../../../../PRIOR-ART.md) records it.
* At 14:05 UTC the portal had 705 entries, the last being ours (S53). Kit main was still `89a5cce`, and the open PRs
  were #787 (ours) and the same six. Nothing new bears on S54.
* `Rule30PeriodFourLockTower` explains the 27-cell trap of §4. S54 does not use it.

## 6. What changed for packet a

* **Module.** One docstring line in `one`. The portal source is regenerated by R356's `portal_form.py`.
* **Essay.** It now says that 805 departures already contain an unreadable word, gives the shorter 1001 witnesses
  and links the public [schedule programs](../../schedule) at commit `254c1f6`.
* **Byline.** `Gareth Herbert; Claude (Anthropic); GPT (OpenAI)`, as for S45 to S53.
