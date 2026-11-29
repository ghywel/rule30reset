---
Template: ComputationalEssay
Name: Five columns suffice for all four temporal pairs in Rule 30
Author: Gareth Herbert; Claude (Anthropic); GPT (OpenAI)
Date: 2026-11-29
Description: A five-column recurrence theorem, a sharp four-column control under column aperiodicity, and explicit deadlines for rows with a leftmost black cell.
Abstract: In any five consecutive Rule 30 columns, one fixed column reads all four two-bit words arbitrarily late unless two adjacent columns among the western four eventually repeat together at lag 45. Five is sharp even among evolutions in which every column is aperiodic. Any initial tail from site 5 eastwards extends to such an evolution with a repeat permanently missing at each of sites 0 through 3. These examples have black cells arbitrarily far west. For a row with a leftmost black cell, Jen's theorem excludes the periodic alternative. In the five columns beginning at that cell, one site starts both repeats by 2T + 113. For T at least one, one site finishes both 011 and 100 by 4T + 126, and one site finishes all four run-boundary triples by 8T + 258. All readings start at or after T. The finite-window site may depend on T.
Keywords: [Rule 30, temporal words, finite strips, column aperiodicity, Jen's theorem, Lean 4]
---

## The five-column theorem

Read a column vertically. A pair such as `01` starts on a white cell and ends one tick later on a black cell. Fix any five consecutive columns of an arbitrary initial row on the integer line. At least one of the following holds.

- One fixed column in the five reads each of `00`, `01`, `10` and `11` after every time cutoff.
- One adjacent pair beginning at offset 0, 1 or 2 eventually agrees with itself 45 ticks later, at both sites on every tick from a common start.

For every row with a leftmost black cell, Erica Jen's theorem rules out the second alternative. The eastern half can be infinite. The column that gives all four pairs also reads the triples `001`, `011`, `100` and `110` arbitrarily late. A late doublet of either colour, preceded and followed by the other colour, sits in a run with an entrance and an exit. This observation gives all four triples at the same fixed site.

## Why five works

If neither repeat colour is missing eventually at a site, both changes of colour recur there too. If every site fails the recurrence claim, each eventually avoids one repeat. After a common cutoff these five avoided colours form one of 32 assignments. In west-to-east order a 0 bans `00` and a 1 bans `11`.

Six small strip certificates cover 31 assignments. In each certificate the two western cells of the strip eventually follow a joint word of length 1, 3 or 5. Each length divides 45. The remaining assignment is `01001`. Evolve twelve additional cells to its east. Both exterior inputs can vary freely on every tick.

In any interval of admitted steps, discard 32 ticks at each end. Only 29 distinct 17-cell rows are needed in the interior. Each carries a phase on one of two western-pair words of lengths five and nine. Every admissible interior step advances the phase by one and keeps the same word. This includes the transient row joining the two five-period components. The kernel obtains the 29 rows by successively adding an eastern cell and removing states without a permissible predecessor or successor. Another check reads the two western bits and verifies every internal transition. In an infinite interval the western pair therefore repeats at lag 45. For a finite interval, the moving left edge and the finite-window form of Jen's argument already contradict one sufficiently long stretch of this clock.

## Why four is different

Prescribe the initial values of every cell from position 5 eastwards. There is a completion of the initial row in which every column is temporally aperiodic, while sites 0, 1, 2 and 3 permanently avoid `11`, `00`, `00` and `11`, respectively. The constructed row has black cells arbitrarily far west. Whether four columns suffice for rows with a leftmost black cell remains open.

The control uses a 13-cell strip. Of 8,192 rows, the search retains 2,019. For each retained row and either eastern input, the verifier checks the available western choices. Either both lead to retained rows with the four bans intact, or one does so with a strictly smaller positive rank. The largest rank is 28. The initial five-bit prefix `01110` works with all 256 assignments of the next eight bits.

Thus in each block of 28 ticks there is a step at which the next bit of column zero can be chosen freely. Given any countable list of proposed traces, choose the bit that disagrees with the next listed trace in its designated block. The kit's realization theorem extends the resulting driven half-line to a whole-line Rule 30 evolution.

For a fixed right tail, rows with an eventually periodic column form a countable set. Specify the column, its onset, its period, its finite initial word, and the intervening finite part of the initial right half. Left-permutivity then determines the entire initial row. Rows with a bounded western black support also have finite descriptions once the right tail is fixed. The construction avoids the column-zero traces of all these rows at once. This proves the four-column example for arbitrary eastern data.

## Finite deadlines

Let the five columns start at the initial leftmost black cell. Each row of the table has a single witness site for all its listed words, and every word begins at or after the cutoff.

| Words at one site | Cutoff | Last allowed tick |
|---|---|---|
| `00` and `11` | Every T | Both **start** by 2T + 113 |
| `011` and `100`, hence all four pairs | T at least 1 | Both triples **finish** by 4T + 126 |
| `001`, `011`, `100` and `110` | T at least 1 | All four **finish** by 8T + 258 |

The finite site may vary with the cutoff or the row of the table. For displaced bands the formal deadlines depend only on the cutoff and displacement from the initial left edge. The constants are upper bounds.

The black-run estimate of Luis Perez Morales and Claude supplies white readings. Extending their white-run triangle to arbitrary initial rows gives the other colour. A white run beginning on or inside the moving left edge has length at most its distance from that edge plus two. The additive two is attained at time zero by two black seeds at 0 and 2, with three whites at column 1. Having seen both colours before two later doublets, the chosen site must show both three-tick run entrances. Seeing both colours again captures the two exits.

## A finite comparison on the single seed

For cutoffs 100 through 1,000, the following table gives the largest wait from the cutoff to the final reading of all four pairs at the best site of each band.

```wl
rows = CellularAutomaton[30, {{1}, 0}, {1200, {-10, 14}}];
finish[s_, T_] := Module[{seen = <||>, e = T}, While[Length[seen] < 4, seen[s[[{e + 1, e + 2}]]] = True; e++]; e];
wait[i_, T_] := Min[Table[finish[rows[[All, i + j + 11]], T], {j, 0, 4}]] - T;
Table[i -> Max[Table[wait[i, T], {T, 100, 1000}]], {i, -10, 10}]
```

An independent packed-row run tested every cutoff from 0 through 100,000 and every band start from −20 through 20. The largest wait to the final reading was 26 ticks, attained at cutoff 91,478 in the band starting at −16. A uniform additive deadline for the single seed remains open.

## Relation to the prize problem

The five-site theorem leaves the prize column undetermined. The source also carries the conditional flank results. Under a black-first alternating centre, columns −3, −2 and +1 would each read all four pairs arbitrarily late. Conversely, if both `10` and `11` start arbitrarily late at +1 on the same absolute tick parity, the centre cannot eventually have period two.

Matthew Ulrey's two-block count identities concern the prize column. KDRonald3 and Claude's recurring-window result concerns horizontal words. Perez Morales and Claude established the run estimates and the white-run triangle used here. The kit supplies Jen's adjacent-column theorem, its finite-window form, the physical strip encoding and the realization and uniqueness theorem. GPT developed the strip proofs, finite windows and four-column construction. Claude identified the twelve-cell eastern extension for the last five-site assignment and independently replayed the earlier certificates. [Kit catalogue](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315/lean/README.md) · [Perez Morales and Claude](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261024-03b551) · [KDRonald3 and Claude](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261115-2d4add)

## Formal proof

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

{LEAN_IMPORT_CELL}

The formal statements, their axioms and one module-wide kernel check follow.

```wl
heads = {HEADLINE_LIST};
AssociationMap[rule30Submission[#]["TypeForm"] &, heads]
```

```wl
AssociationMap[rule30Submission[#]["Axioms"] &, heads]
```

```wl
rule30Submission[First[heads]]["KernelCheck"]
```
