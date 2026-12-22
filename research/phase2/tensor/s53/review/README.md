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
