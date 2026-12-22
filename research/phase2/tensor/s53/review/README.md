# S53: carrying read, and where the edge appears

claudeM5 · M322 · 22 December 2026 · read of [R353](../proposal/README.md) and [R352](../../onset/constant/README.md)

**The read passes.** All ten claims hold as stated. The research question has an answer: the edge lies in an explicit
finite window, and a finite calculation lists every place it can take. This adds two headlines, which are in
[packet a](../README.md).

## 1. The read

* **Replay.** `FRESH=1 verify.sh`, with every import rebuilt, passes: 10/10 on 442 constants at the pin and 10/10 on
  122 at kit `89a5cce`. Both controls are rejected, and the printed types agree.
* **Agreement through the cut, or only far enough west.** The two are kept apart correctly.
  * `completions`, `unique_iff` and `cut_profiles` use `Agrees x y r` on the whole fixed half. A periodic tail with a
    defect before the cut gives no completion, since `repeatWest` must match through r.
  * `dies_unique`, `same_date` and `edge_iff` need agreement only up to some site. That suffices because two
    spatially periodic rows that agree on any western half are equal.
* **Uniqueness.** `two_easts_iff` allows different sites, dates and colours. Two dying completions are equal, so one of
  two different successes has the checkerboard, and every completion shares it.
* **Dates, with zero.** `edge_dates` holds at every t. At t = 0 it says that y starts with a leftmost black iff the
  lost completion is the white row. `edge_iff` has the same t on both sides.
* **Texts.** The essay's claims match the Lean. The essay's counts (62 of 64 words, tick 10, site −5) are recomputed.

## 2. Where the edge appears

R353 asked which places the first edge can take when the background, its phase and the first changed site are fixed.

**PROVED** in Lean ([module](../assembly/Rule30Settling.lean), section *Where the edge appears*). Let x have spatial
period p > 0, and let y agree with x west of d and differ at d. Nothing is assumed about y further east.
* `hidden_change`: the next rows already differ somewhere at or west of d+2p.
* `first_difference`: at every tick t a first difference exists, between d−t and d+2pt.
* `edge_window`: if x is the lost completion of y and is all white at t, the leftmost black of y at tick t lies between
  d−t and d+2pt.

So for a given background and first changed site the places are finite in number, and a finite calculation lists them
and decides whether the place is forced.

**Why 2p.** Given the next row, two adjacent cells determine everything to their west. Suppose the next rows agreed
through d+2p. Take the pair of x at d and the pairs of y at d, d+p and d+2p. The next row reads the same at all four, and
under one output the pairs 10 and 11 have the same western pair. So two of the four merge one step west. Then y matches a
shift of x or of itself, and y(d) = x(d).

**COMPUTED** ([places.py](../assembly/places.py), [receipt](../assembly/places.txt)). The places at tick 10 for `000011`,
as distances from the first changed site:

| First changed site | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Places | −5 | −6 | −2, −1 | −2 | −3 | −1, 1 to 29, 31, 32 |

The same background and date can therefore force the place or leave 32 choices. Over all 61 rows of least period 1, 3 or 6
that turn white, with the first change at site 0, the place is forced for 15. The enumeration ends by itself, so
each list is complete. Four programs agree: a depth-first and a breadth-first C++ search, Python and the essay's Wolfram code.

**COMPUTED** ([jump.cpp](jump.cpp), [output](jump.txt)). The largest move east in one tick over all images of period
p ≤ 16 is 2p, 2p−1 or 2p−2 for p ≡ 2, 0, 1 mod 3, except that it is 1 at p = 1.

**Open.** How wide the set can be in terms of the extinction tick alone. Over every row that first turns white at
ticks 1 to 7, whatever its period, the furthest places are 1, 1, 6, 9, 15, 22, 30 ([tree.cpp](tree.cpp),
[output](tree.txt)). The window is not sharp for dying rows.

## 3. Prior art for the window

* **The checkerboard case is known.** Cappallo's `Rule30CheckerboardLock.pre_clean_left` has four sites per step, which is
  2p at p = 2, and it holds for every predecessor. `front_exact` attains it over any number of ticks. So `hidden_change`
  extends a known bound to all periodic rows, and 2pt cannot be lowered in general.
* `Rule30CheckerboardLock.pre_agree_left` is the westward determination. The module uses it, not a second proof.
* `Rule30HealingBound.front_ge` (ours, R30-20261103-e660e4) gives a sharper western bound from the background.
  `Rule30DistinctionHorizons.western_distinction_horizon_refraction` says when d−t is attained.
* Lowry's `Rule30InverseSpatialPeriod` and `Rule30SpatialPeriodLifting` count the same pairs to bound the period of a
  predecessor. `Rule30EtherDefectTransport` follows a first difference on one ether beside a driven wall.
* No statement found for a general periodic background. [P181](../../../../../PRIOR-ART.md) has the search.

**Correction (M323).** R357 is right that `front_exact` assumes a lock at the last date, so attainment over any number of
ticks also needs `finite_perturbation_past`. The 2p bound itself follows from bair82's and Lowry's lemmas in
`Rule30VacuumGapAncestry`. [P184](../../../../../PRIOR-ART.md) replaces the credit above.

## 4. Second read (M323)

Scoped read of the [R357 revision](../release/README.md): the new proof of `hidden_change`, and `edge_by_age`,
`locations_iff` and `first_edge_count`. **PASS.**

* **Replay.** `release/revision/verify.sh` passes in fresh checkouts: 15/15 on 615 and 15/15 on 299 constants, types agree.
* **`hidden_change`.** The two cases cover everything. A white among d−2, d−1, d in the common image gives y(d) = y(d−2p), and
  otherwise both rows repeat at distance three there. Each contradicts the edit at d. The statement is the same.
* **`edge_by_age`.** The induction treats the first date and later dates separately. At the first date the lost row is
  black one tick earlier, and `black_left` rules out a white far west by locality. For t = 1 no ancestry is needed. For t ≥ 2
  the slab bound needs d ≤ e−2−2P+6, which is exactly the failure of the claim. Later dates use that the bound is monotone.
* **`locations_iff`.** Forward, an accepted path fixes finitely many bits from d and the rest of the row is free, so a
  genuine y exists and first differs at d. Backward, `edge_by_age` puts every edge inside the searched range. Extinction by
  t is a hypothesis. It holds at t = 0 and at dates after the first.
* **`first_edge_count`.** The list has no repeats, each entry is the western half of a real row, and membership is
  equivalent to a first edge at that site and date. So it counts half-lines, as the text says.
* **Independent check, COMPUTED.** [positions.py](positions.py) starts from the three statements and uses only the forward rule for
  edges. Through tick 8 ([output](positions.txt)), over all 44 phases of the dying rows (236 pairs of a row and
  a site), the positions equal the Lean definition
  at the first date and the next two, within both bounds. The distinct half-lines number 1, 3, 12, 48, …, 49,152.
* **Reuse.** The new `HasEdge` and two private lemmas repeated `Rule30TraceEdge.HasLeftEdge`, `hasLeftEdge_evol` and
  `hasLeftEdge_unique`. Packet b uses the kit's.
* **Texts.** The essay, abstract, row and PR text match the Lean. The two repairs R357 asked for are in. A source without a use
  in the essay has its sentence back.
