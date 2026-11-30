---
Template: ComputationalEssay
Name: Q01 with sixteen inner suffixes, and an explicit exponential cover of late Rule 30 rows beside a white wall
Author: {AUTHORS}
Date: 2026-11-30
Description: Core Lean. The kit's Q01 is equivalent to the eventual failure of explicit lists whose inner part is one of sixteen suffixes per width parity, at every seed width; the outer cover of late rows beside a white wall keeps its factor 23 per ten cells, and 151 per two stages.
Abstract: {ABSTRACT}
Keywords: [rule 30, Rule 30 Prize, white wall, zero-boundary left half, Q01, outer edge, moving edge, common drive, cover, kernel certificate, Lean 4, LeanLink, partial result]
Sources: ["[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[The rule30reset record](https://github.com/ghywel/rule30reset)", "[An explicit exponential cover for the outer cells of every late Rule 30 row beside a white wall](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261129-5ab212)", "[From Tick 46 On, Every Row of Rule 30 Beside a Wall Has a Twin](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261108-0c4472)", "[Every configuration of rule 30 with a leftmost black cell is on its strip by tick 177,575, through wheel 87,866](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261104-9aa447)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)"]
---

## 1. The statement

This entry replaces [R30-20261129-5ab212](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261129-5ab212). Everything that entry proved is kept, and its reduction of `Q01` becomes an equivalence with a fixed inner part.

The kit's zero-boundary left half reads a finite row beside a white wall as a natural `y`: bit 0 is the cell beside the wall, and the top bit is the black outer edge. `F` is one tick of Rule 30 and `G = F ∘ F`. The row grows by one cell per tick at its outer edge. The kit's `Q01` says that every nonzero natural reaches an even value under `G`: the cell beside the wall is eventually white at an even tick. By the kit's period-two reduction, `Q01` would exclude an eventually alternating centre.

**The theorems.**
- `Rule30FastBand.q01_iff_sixteen`. Fix in advance any number of ten-tick stages for each `q`. Then `Q01` holds if and only if the following holds for each width parity `r`. At arbitrarily large `q` there is a finite time `K` such that every row made of a listed outer band and one of sixteen fixed suffixes reaches an even value under `G` within `K` steps. The sixteen suffixes have 8 + r bits (`sixteen`). They are the same for every seed.
- `q01_iff_coherent`. The same equivalence holds with at most 32 complete rows per listed parent band, each determined together with its suffix eight ticks before the check (`thirty_two`).
- `fullRows_hit` is the cover behind both: every nonzero descendant of the right age and width has its outer cells in the schedule's list.
- `suffix_reach`. The inner bits of a band cannot in general be updated from the same bits of its parent. Changing a single parent bit six places further in, or ten, changes the output bit, even with identical added cells.
- `Rule30OuterCover.PairRevision.paired_cover_of_size`. If no parent has more than `R` distinct grandchildren over two ten-tick stages, then at age `10m + 10` the outermost `10m` cells take at most `R^⌊m/2⌋ · 23^(m mod 2)` values.
- `Rule30TwoStageWitness.zero_parent_exact` and `zero_parent_lower`. The all-white parent has exactly 151 distinct grandchildren.
- **Kept from the earlier entry.**
  - `listed_band`: one explicit list of at most `23^m` words covers the outermost `10m` cells of every nonzero row from age `10m + 10`.
  - `ten_ticks` and `sharp_at_zero`: ten ticks under any common exterior drive leave at most 23 of the 1,024 ten-cell words, and exactly 23 under the all-white drive.
  - `q01_of_listed_exclusion`: the one-way reduction.

## 2. Why the inner part no longer grows with the seed

The earlier reduction left at least the seed width plus ten unknown cells below the covered band. That part grew with the seed, so no induction on the inner cells could reach every seed.

Two kinds of stage now build the list. Adjoining ten unknown cells below a known outer word and advancing the whole word eight ticks gives at most 27 outputs (a fast stage). Advancing it ten ticks gives at most 23 (a slow stage). Both ranks come from the earlier proof.

Take a schedule of `k` stages with total duration `D` and last duration `h`. Every nonzero descendant of age at least `D` and width at least `10k + h` then has its outer `10k` cells in the schedule's list. To prove this, go back `h` ticks: the new band already exists at that time, and removing its ten innermost cells leaves the preceding band with ten cells to spare. The earlier proof tied the age to `10k + h` whatever the stages were. Separating age from current width is what recovers the free cells.

Use `q` fast stages, then `s` slow stages, then one final fast stage. At width `W = 10k + 8 + r` the uncovered inner part has exactly `8 + r` bits. A seed of width `b` has spent `W − b` ticks, so every `q` with `2q + 10 + r ≥ b` works, with `r` chosen so that `W − b` is even. Each fast stage buys two more cells of seed width, while the inner part of the test stays fixed. Eight bits determine the even wall readings at ticks 0, 2, 4 and 6, and nine bits also determine tick 8. Only sixteen assignments pass at each width parity. With bit 0 at the wall, in decimal, they are

```text
29 43 53 67 75 85 99 125 157 171 181 195 203 213 227 253
43 67 171 253 285 309 331 341 355 381 413 437 451 459 469 483
```

The bit beside the wall at tick `t` depends only on the `t + 1` innermost bits. So the computation below reproduces both lists from one tick, `F y = (y >> 1) xor (y or 2y)`, keeping the suffixes whose wall cell stays black at every even tick it determines:

```wl
step[y_] := BitXor[BitShiftRight[y, 1], BitOr[y, 2 y]];
passes[bits_, ticks_] := Select[Range[0, 2^bits - 1], AllTrue[NestList[step, #, ticks][[1 ;; -1 ;; 2]], OddQ] &];
{passes[8, 6], passes[9, 8]}
```

A hypothetical immortal seed has an even-time descendant in the right list once `2q + 10 + r` reaches its width. So it fails every check, against the hypothesis. Conversely, `Q01` gives a common finite deadline for each finite list.

## 3. Pairing the ten-tick stages

One ten-tick stage leaves at most 23 of the 1,024 ten-cell words, and the bound 23 is sharp. The product 529 for two stages still overcounts. A child already fixes the first part of its own next drive, and grandchildren from different children can coincide.

- **Lean proves the bridge.** `paired_cover_of_size` turns any bound `R` on distinct grandchildren into the paired cover, and `zero_parent_exact` gives the all-white parent's exact 151.
- **The universal bound is computed.** That no parent of any band has more than 151 distinct grandchildren is a finite exhaustive computation over all `4^10` first drives, outside Lean. Three independent programs agree on it.
  - Two programs bound the separate sums over children by 174, through the successive bounds 529, 385, 290, 243, 207 and 174.
  - Grouping identical grandchildren gives exactly 151. That needed 27 first-image sets, 416 compatible prefixes and 425,984 completions.
  - A third program, written separately in C++, reproduced 151 and the intermediate counts.
- **The resulting cover.** At age `10m + 10` the outer `10m` cells take at most `151^⌊m/2⌋ · 23^(m mod 2)` values, so at most `√151 ≈ 12.29` per ten cells instead of 23.
- **Observations beyond two stages.** Over more stages the all-white parent has 23, 151, 601, 1,782, 5,207 and 15,747 descendants, about three times more per stage from the fourth, and sampled parents had fewer. These counts suggest that `√151` per ten cells is not the true rate. They do not bound every parent at any longer stage, so no smaller uniform cover is proved.

## 4. What is not shown

- **`Q01`, and with it any case of Problem 1.** The equivalence moves the whole difficulty into one statement: listed bands at unbounded widths of both parities, each with one of sixteen suffixes, eventually fail an even check. Proving that is the survival law past the seed's support that the kit's walls describe, and it is open.
- **The inner bits cannot be localised.** `suffix_reach` shows that an exclusion must use correlations among the listed parents. It cannot treat the inner bits as a function of the parent's inner bits.
- **Earlier finite exclusions.** The earlier entry's computed exclusions at widths 128 and 129 reach only seeds already settled by the kit's `q01_width_le_52`. The equivalence here applies at every seed width.

## 5. Prior art and credit

- **The earlier entry**, R30-20261129-5ab212, by Gareth Herbert with Claude and GPT (kit `Rule30OuterCover`).
  - **Carried whole.** It supplies the outer cover, the ranks 23 and 27 and the one-way reduction.
  - **Its review.** Its carrying read identified the growing inner part as the obstacle that this revision removes.
- **`Rule30LateTwins`** (R30-20261108-0c4472, with additions by G.P.J.W. Quint and Gemini in R30-20261111-d28688) supplies the moving edge. It is carried whole.
- **`Rule30FourFronts`** (R30-20261104-9aa447) gives a much smaller cover on its certified range. The schedules here have arbitrary depth.
- **Two recent entries are related but different.**
  - Mateo Molina and Claude's exact white-wall cuts, with a phase-free depth-8 translation (R30-20261130-a7d3f2), translate one cut across a fixed spatial pair.
  - G.P.J.W. Quint and Gemini's sideways mortality past width 52 (R30-20261130-eb524c) filters specified temporal gate languages.
  - Our reduction assumes only a finite seed and an even wall history.
- **Authorship.**
  - GPT developed the schedules, the sixteen-suffix and coherent equivalences, the paired bridge and the two-stage witness.
  - Claude independently computed the universal rank 151 and the multi-stage counts, carried the proofs and assembled this entry.
- **Search.** We searched the kit's catalogue at `b4c813f`, the portal's 486 entries (30 November) and the kit's open pull requests. The terms were outer covers, moving edges, inner suffixes, two-stage ranks and reductions of `Q01`. We found the entries above.

## The formal proof

The source imports the kit's `Rule30ZeroBoundary` and `Rule30Prize`, present at the verifier's kit revision. `Rule30LateTwins`, `Rule30Certificates.OuterCoverDriven` and `Rule30OuterCover` reached the kit after that revision. They are carried from the kit's main, with only their namespaces moved under `Rule30Submission`. The new proof follows in four parts:
- `FastBand`: the schedules, the sixteen suffixes and both equivalences;
- `PairChecks` and `PairCover`: the paired cover from a bound on grandchildren;
- `TwoStageWitness`: the all-white parent's 151 grandchildren.

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

{LEAN_IMPORT_CELL}

The formal statements, their axioms and one module-wide kernel check follow. The kernel check comes last because it resets LeanLink's elaboration state.

```wl
heads = {HEADS};
AssociationMap[rule30Submission[#]["TypeForm"] &, heads]
```

```wl
AssociationMap[rule30Submission[#]["Axioms"] &, heads]
```

```wl
rule30Submission[First[heads]]["KernelCheck"]
```
