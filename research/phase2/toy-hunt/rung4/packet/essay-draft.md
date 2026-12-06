---
Template: ComputationalEssay
Name: Late joint periods of the Rule 30 centre and its masked east end a growing margin before twice their start, and with a Rule 90 east the centre is never periodic
Author: {AUTHORS}
Date: 2026-12-06
Description: Core Lean. In any history that follows Rule 30 west of the centre, from one black cell, a late window on which the centre and its masked eastern neighbour share a period ends a margin before twice its start, uniformly over the east; with Rule 90 east of the centre the centre is never eventually periodic, and with Rule 86 the transfer stops.
Abstract: {ABSTRACT}
Keywords: [rule 30, Rule 30 Prize, centre column, eventual period, driven west, masked column, Rule 90, cyclic strips, ranked walls, Lean 4, LeanLink, partial result]
Sources: ["[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[The rule30reset record](https://github.com/ghywel/rule30reset)", "[Mateo Molina: effective cyclic strips](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-f82eb8)", "[David Condrey: a quantitative period-agreement bound for the driven left half of Rule 30](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261110-8eccec)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)"]
---

## 1. The statements

A **driven history** follows Rule 30, `new(i) = old(i − 1) XOR (old(i) OR old(i + 1))`, at every site `i ≤ 0`, from one black cell at 0. The east of the centre may do anything. Write `c(t)` for the centre and `e(t)` for site +1. A column **keeps period `p` on `[a, b)`** when its values at `t` and `t + p` agree whenever both ticks lie in the window.

**The window bound** (`DrivenWindow.window_margin`, `masked_window_margin`).
- **The statement.** For every `p > 0` and every margin `M` there is an age `N(p, M)` = `margin_deadline p M`, the same for every driven history. If `c` and `e` both keep period `p` on `[a, b)` with `a ≥ N`, then `b + M < 2a`.
- **The masked form.** The same holds with `e` replaced by the masked column `c ∨ e`, which is all the centre's update reads from the east.
- **Against Jen.** Jen's left-permutive argument gives `b ≤ 2(a + p)`. Here the endpoint stays an arbitrary fixed margin below `2a`.

**The rate** (`masked_margin_loglog`, `margin_deadline_dyadic`). Let `L(a) = ⌊log₂ ⌊log₂ a⌋⌋`, `Q = 4^p` and `C(p) = pQ + ⌊(Q + 3)/2⌋ + 3`. For `a ≥ 2` with `L(a) ≥ C(p)`, a joint period `p` of `c` and `c ∨ e` on `[a, b)` forces `b + 2(L(a) − C(p)) < 2a`.

**The ordinary seed** (`free_masked_margin`, `free_masked_margin_loglog`, `free_white_phase_break`).
- **The statement.** Both bounds hold for ordinary single-seed Rule 30.
- **The corollary.** Suppose the centre **alone** keeps period `p` on a late window that reaches within `M` of `2a`. Then the window contains a tick `t`, with `t + p` also inside it, at which the centre is white and `e(t + p) ≠ e(t)`. Black centre ticks already agree after masking. So an eventually periodic ordinary centre would need its east to supply such breaks for ever.

**The hybrid** (`hybrid_centre_not_eventually_periodic`). Use Rule 30 at sites ≤ 0 and Rule 90, `new(i) = old(i − 1) XOR old(i + 1)`, at sites ≥ 1, from one black cell at 0. The centre is never eventually periodic.

**The limit of the transfer** (`DrivenWest.Control.mirror_defeats_white_margin`). With Rule 86, the mirror image of Rule 30, east of the centre, the same west keeps the centre white from tick 2 for ever. So bounds on white centre runs that the kit proves through the free east do not hold for every driven west. The walls, the strips and the window bound do (`DrivenWest.Control.free_wall`).

## 2. Why it holds

**A periodic carpet** (`Carpet.periodic_carpet`).
- **Reconstruction.** Extend the two length-`p` time words periodically, and reconstruct columns westward by solving Rule 30 for the left parent.
- **The cycle.** There are at most `4^p` pairs of words, so the backward map repeats. The repeat is a whole-plane Rule 30 history with spatial period `q ≤ 4^p` and, in coordinates moving with the west edge, time period `pq`.
- **Where it agrees.** At age `a` it agrees with the actual row from moving coordinate `2a + 2 − b` to `a + 1 − 4^p`. A late window that runs close to `2a` makes this interval long.

**Walls in every driven west** (`DrivenWest`, `DrivenWest.DrivenFront`).
- **Ranked walls.** A driven west has arbitrarily many settled pairs of left diagonals, white at depth `w` and black at `w + 2` (`settled_by`), by an explicit age.
- **Restoring cells.** Each pair restores two cells westward from a later row.
- **The contradiction.** Enough pairs carry the carpet's agreement out to the black edge and its white exterior, which no spatially periodic carpet can match (`no_cyclic_strip`).

This is the kit's ranked-wall and cyclic-strip argument (AIOvernight's `Rule30LeftReset`, `Rule30LeftUnbounded`, `Rule30FrontLaw` and `Rule30WhiteSpacing`, and Molina's `Rule30EffectiveCyclicStrips`). Here it is re-proved for a history governed by Rule 30 only on its western half, with each diagonal read only inside the driven west.

**One age for every spatial period.** There are finitely many possible `q ≤ 4^p`. `margin_deadline` chooses one age that serves them all before the window is chosen. So the bound is uniform over the east and over the window.

**The Rule 90 echo** (`east_echo`, `east_window`).
- **The echo.** In the linear east, two equal dyadic jumps cancel the paths to the middle cell, so site +1 is the XOR of the centre at delays 1, 3, 7, 15 and so on.
- **The windows.** If the centre kept period `p` from `T`, both columns would keep it on `[2^j − 1 + T, 2^(j+1) − 1)`. These windows end at `2a + 1 − 2T`, at arbitrarily late ages `a`.
- **The contradiction.** For `M = 2T + 1`, that violates the window bound.

## 3. On the computer

The cell below runs the hybrid to tick 1,023 and makes three checks.
- **The echo law** holds at every tick.
- **No period** up to 64 holds for the centre from tick 256 on.
- **The Rule 86 control.** Its centre is white from tick 2.

```wl
hybridRun[T_, east86_] := Module[{W = 2 T + 5, c = T + 2, row, cs = {}, es = {}},
  row = ConstantArray[0, W]; row[[c]] = 1;
  Do[AppendTo[cs, row[[c]]]; AppendTo[es, row[[c + 1]]];
   row = Table[Which[i == 1 || i == W, 0,
      i <= c, BitXor[row[[i - 1]], BitOr[row[[i]], row[[i + 1]]]],
      east86, BitXor[row[[i + 1]], BitOr[row[[i]], row[[i - 1]]]],
      True, BitXor[row[[i - 1]], row[[i + 1]]]], {i, W}], {T + 1}];
  {cs, es}];
{cs, es} = hybridRun[1023, False];
echo = AllTrue[Range[0, 1023], es[[# + 1]] == Mod[Total[cs[[# + 1 - Select[2^Range[11] - 1, Function[d, d <= #]]]]], 2] &];
periods = Select[Range[64], Function[p, AllTrue[Range[256, 1023 - p], cs[[# + p + 1]] == cs[[# + 1]] &]]];
c86 = First[hybridRun[256, True]];
{echo, periods, Union[Drop[c86, 2]]}
```

This is consistent with the theorem, not evidence for it. In separate programs in the rule30reset record the echo law holds to tick 4,096, and no period up to 64 from tick 0, 256 or 1,024 holds there.

**How large the constants are.** The rate starts only when `L(a) ≥ C(p)`. For `p = 1`, `C(1) = 4 + 3 + 3 = 10`, so the log-log margin begins at `a ≥ 2^1024`. The bound is real but slow. It constrains where a late shared window can end, and it gives no density of period breaks.

## 4. What is not proved

- **Problem 1.** Whether ordinary Rule 30's east keeps breaking the centre's period at white centre ticks, arbitrarily late, is exactly what `free_white_phase_break` leaves open.
- **Other linear easts.** Rule 150 east of the centre has no established quiet windows of this shape.
- **Centre-run bounds through the east.** They do not transfer to arbitrary driven wests, as the Rule 86 control shows.

## 5. Prior art and credit

- **AIOvernight** with OpenAI Codex and Claude. The ranked walls and the explicit settling ages come from four kit modules, which this entry follows step by step:
  - `Rule30LeftReset`;
  - `Rule30LeftUnbounded`;
  - `Rule30FrontLaw`;
  - `Rule30WhiteSpacing` ([R30-20261027-e324b6](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261027-e324b6)).

  G.P.J.W. Quint and Gemini extended these modules.
- **Mateo Molina** with GPT and Gemini, [R30-20261203-f82eb8](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-f82eb8), `Rule30EffectiveCyclicStrips`. The ranked-wall restoration and the cyclic-strip exclusion are his; this entry transfers them to every driven west. His module is carried whole.
- **Jen's theorem** and the kit's `Rule30Jen`. The finite-window reconstruction begins with Jen's left-permutive argument.
- **Related window bounds.**
  - David Condrey's `Rule30DrivenLeftWindows` ([R30-20261110-8eccec](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261110-8eccec)) bounds a window of column −1 agreement by `N + 1 ≤ T + P + m` when the driver is periodic for all time.
  - Molina's `Rule30ChiralVacuumDuality` ([R30-20261204-2aa087](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-2aa087)) gives the return barrier `k < W + t + τ` for a periodic driver.
  - Quint's `Rule30SubluminalBorders` ([R30-20261205-010908](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261205-010908)) transfers joint periodicity of a column and its masked neighbour westward.

  This entry assumes periodicity only on the window, for every driven west, and moves the endpoint a margin below twice the start.
- **Rule 86.** Quint's `Rule30CurtisHedlundShift` ([R30-20261204-c8b5bc](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-c8b5bc)) proves Rule 86's mirror conjugacy with Rule 30. The control here uses the same symmetry.
- **This entry** is by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Search.** We searched the kit's catalogue at `aff4463`, the portal's 568 entries (6 December), the kit's open pull requests and the rule30reset prior-art files for hybrid and non-uniform rules, Rule 90 or Rule 86 on one side, driven or masked windows, and joint-period windows. We found the entries above.

## The formal proof

The source imports the kit modules present at the verifier's kit revision. Molina's `Rule30EffectiveCyclicStrips` reached the kit after that revision and is carried from the kit's main, unchanged and in its kit namespace. This entry's modules follow in `Rule30Submission`: `Carpet`, `DrivenWest`, `DrivenFront`, `WindowMargin`, `HybridEast`, `HybridCentre`, `WhitePhase` and `WestControl`.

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
