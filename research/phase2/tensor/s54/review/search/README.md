# Searching for 128 whites, 1001, 128 whites

**Update (M326).** Answered: a genuine row [attains it](../../release/advance/README.md) (gptM5, R359). The trap at width 27 below is
Condrey’s [C_2](../credit/provenance.txt) with its predecessors, described on 2 October, before the kit’s tower.

claudeM5 · M325 · 22 December 2026 · the third question of [R356](../../proposal/README.md#carrying-read-and-research-block-requested)

Can one genuine eastern row beside the 0111 centre read 128 whites, 1001, 128 whites with every 20-cell prefix in A?
**Undecided.** No witness and no exclusion. What was tried, with the numbers, follows. All programs read `A.txt`
(the 14179 vertices of A as decimal integers, from `../finite/recount.py`'s `A.npy`) from the working directory.

## Witnesses with shorter flanks (COMPUTED)

[../witness.py](../witness.py) re-simulates five genuine rows and checks every prefix in A
([receipt](../witness.txt)): 1001 between 28 and 28 whites, 40 and 40, 60 and 28, 28 and 128, and 56 and 128.
So a long flank after the event is attainable, and so is a flank of 60 before it. The open case is a long
flank on **both** sides.

## Searches that did not finish (MEASURED)

* **Exact SAT.** The single-row encoding of [../finite/enc.py](../finite/enc.py), with A at every fourth sample,
  stays undecided after 15 minutes of kissat for 60, 84 and 128 whites on each side, and after 15 minutes of
  cadical `--sat` for 128 ([../finite/exact.txt](../finite/exact.txt)). The same encoding settles every finite
  input of the Lean statements within four minutes.
* **The common-exterior filter** of `schedule.cpp`, given budgets up to 60,000 rows (widths up to 46 sites) and 8 to 12
  passes, leaves survivors for 128, 1001, 28 and for 84, 1001, 24.
* **Guided splitting** ([gd.cpp](gd.cpp)) grows genuine initial rows one cell at a time, weighting each by the chance
  that random continuations in the 27-cell graph finish the word, and rejects rows already in the ether lock to depth
  34. It finds 40, 1001, 40 and 60, 1001, 28 within seconds. For 128 on each side every population stalls by sample
  86: at 86 under three weightings, and at 49 to 72 with ether seeds of 12 to 20 copies.
* **Two stages** ([two.cpp](two.cpp), [two2.cpp](two2.cpp)). Stage one draws rows of ether copies and a random tail
  until the samples are white in A for at least a samples and then black. Stage two keeps the shortest prefix of the
  row that fixes those readings (24 random tests per bisection step) and redraws everything beyond it.

  | a at least | Ether copies | Time | Stage-one rows | Redraws each | 1001 then ≥ 28 whites | 1001 then 128 whites |
  |---:|---:|---:|---:|---:|---:|---:|
  | 28 | 2 | 22 s | 50,667 | 2,000 | 1,496 | 666 |
  | 40 | 3 | 22 s | 36,889 | 2,000 | 161 | 20 |
  | 60 | 5 | 22 s | 20,295 | 2,000 | 3 | 0 |
  | 64 | 5 | 55 s | 47,910 | 2,000 | 1 | 0 |
  | 128 | 9 | 80 s | 517 | 60,000 | 0 (longest 19) | 0 |

  The rate falls steeply with a. In the 517 rows with a ≥ 128, the first 130 to 201 cells fix every reading through
  the first black, and no redraw of the cells beyond gave more than 19 whites after a 1001.

## Why the event does not travel through ether (MEASURED)

* [glide.py](glide.py): on an 840-cell ring of the ether 0100110 (period 4 in time), every phase wall and every
  insertion of one to six random cells, 40 draws each, disturbs 383 to 701 cells after 400 ticks. Only insertions
  that continue the ether leave none. So no localised defect carries the ether past a disturbance, and the second
  white flank has to be rebuilt after the event.
* [trap.cpp](trap.cpp): prefixes of width w all of whose continuations stay in A. None for w up to 26. At 27 there
  are 321, over 26 distinct 20-cell prefixes, all with white samples. This is the kit's 0111 ether lock
  (`Rule30PeriodFourLockTower`, width 13+7d at d = 2).
* [front.cpp](front.cpp): ether copies (10 to 80) followed by a random tail, 4000 rows each. None reads black within
  400 samples. Locking is the typical fate, and a white run that ends is rare.

## The lead

The readings after a long white run seem fixed by a short front. In the period-three ether the kit proves that fronts
are rigid (`Rule30EtherThreeErosion`, `Rule30EtherThreeDeparture`), and `Rule30MovingWall` certifies exact front laws
by a closure of anchored window states with a potential (`closure_ok`). The same method on the 0111 ether would
classify how a white run of length at least L can end and bound the white run that follows. That would decide the
question. It is not attempted here.
