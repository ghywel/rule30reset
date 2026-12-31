---
Template: ComputationalEssay
Name: One record of births and deaths fits every rational density of the Rule 30 centre column
Author: {AUTHORS}
Date: 2026-12-31
Description: Histories that follow Rule 30 except at some old black cells of a fixed interval can share all row totals of births, survivals and deaths, and still have centre columns of every rational density.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 2, cellular automata, density, periodicity, barrier]
Sources: ["[Rule30Realization in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Realization.lean)"]
---

## Totals over a row

Rule 30 turns each cell $x_i$ into $x_{i-1} \oplus (x_i \lor x_{i+1})$. For a black cell this is the opposite of the cell to its west.
So a black cell survives exactly when the cell to its west is white. In a run of adjacent black cells the western end survives and the others die.

Suppose we watch whole rows and write down only totals. At each tick some white cells turn black, some black cells survive, some die, and the other cells stay white.
For each of these four events we note how many cells had it and the sum of their positions. Together the two numbers give the mean position. The list for all ticks is the **record** of a history.

The table shows the record of the true pattern at the first ticks. Each entry holds a number of cells and a sum of positions. At tick $t$ the cells from $-(t+1)$ to $t+1$ are counted.

```wl
step[x_] := BitXor[4 x, BitOr[2 x, x]];
tally[z_, t_] := With[{p = Flatten[Position[Reverse[IntegerDigits[z, 2]], 1]]}, {Length[p], Total[p] - (t + 2) Length[p]}];
record[x_, y_, t_] := With[{o = 2 x, all = 2^(2 t + 3) - 1},
   tally[#, t] & /@ {BitAnd[all - o, all - y], BitAnd[all - o, y], BitAnd[o, all - y], BitAnd[o, y]}];
truth = NestList[step, 1, 481];
TableForm[Table[record[truth[[t + 1]], truth[[t + 2]], t], {t, 0, 7}],
  TableHeadings -> {Range[0, 7], {"stay white", "are born", "die", "survive"}}, TableDepth -> 2]
```

The centre is one cell of each row. Could a record of all the rows settle what it does in the long run?

## What a claimed history may get wrong

We put a claimed history of the single black cell to these tests.

* The rows are genuine up to tick 481, and no black cell lies outside the light cone.
* Every white cell follows the rule, so every birth is right.
* No two adjacent black cells both survive.
* Every cell outside the interval from $-198$ to $131$ follows the rule.
* Each row has the number of black cells and the sum of their positions that the rule gives from the row before.

This leaves one freedom. Inside a fixed interval of 330 cells the wrong old black cells may survive, as long as their number and the sum of their positions are right at every tick.

## One record for every density

From tick 508 on, time is cut into blocks of $16, 18, 20, \dots$ ticks. For every infinite sequence $b_0, b_1, b_2, \dots$ of zeros and ones there is a history that passes all the tests,
and all these histories have the same record. In block $k$ the centre is white throughout if $b_k = 0$. If $b_k = 1$, it is black at $8 + 2k$ of the $16 + 2k$ ticks (`one_record`).

If every $b_k$ is 0, the centre is white from tick 508 on. For every fraction $a/q$ with $0 < a \le q$, another sequence gives a centre that is not eventually periodic and has density $a/q$
(`one_record_every_density`). So every rational density occurs with one and the same record. An argument that uses only these tests and this record cannot decide whether the centre column is eventually periodic (Problem 1) or whether its density is one half (Problem 2). In Lean this is `one_record_decides_neither`.

The next cell holds the whole construction. It has the 27 rows of the interval that lead from the genuine row at tick 481 to the first block, and then the moves explained below. A computer search found them.

```wl
(* the interval at ticks 482 to 508 *)
entry = FromDigits[#, 36] & /@ {
  "d7yd1w9j15wdgk1xot5mddvh36gsio9plp4quj90c3unrjcd0a7w08696dvn1tuh", "crurox6d4t28r0yair41m7u7eubuymbi4bdv3b2pudg2g96vwrkjhrjm4pfpysbb",
  "eam6o6abkfyyo9bhcypgec7vfmwm34av8wf50x730rk7b74gaejd0ppv2od8r4wg", "ap929ur7083ff80navx71qznwcgp0tqb40h32rh847refpt0836vgssyea62g29l",
  "gqvwwejb8inglp1t7nj8rsof5ixzg6nr1bul0jdso8v9vglvctowddma4hhx6zo7", "apgmv8vetrbn8ckbs0v9p80fry216ydrl64n8qsy2zgf1vr431fqsr1c7md5svxs",
  "gnf4yn4v3xfwhehqptr5bpbc9hisjguma1rvoif3nfwljz85jg9pvywhhp714xax", "bmxjsw2gvu2f5y75jb5hmasq9qtjgeuejd1ydx4vpo5dic3oapdjmjkyg8lbu2uu",
  "hkmkffs3oouarre8uvfqq7tik7pfmku0wun37l19aym59j8m10zh57km67z63b4k", "e8ugajlhgz3k6933ra5e51qbl1gn1nbbqw977s4cwy117utg0dry8fjgqsen7p2u",
  "ayy1yk5pyjb6wkiq7vj4zhkp4vwgpxigmrvpqaqpm61u0jezah3zaqfgwqs8xhg4", "g2q9t57k8tg9qcvnvr6a8ihdcbbwsr8qyxotj9c0uv0tdv5mdc0dh4j31icjvzzq",
  "bvvqf79elt0gq23pmz12pby6c7eqnzp7vgf7ootmtssb0w4o57dpq4pxtxjqllxw", "hwr7uxnqihitibh3slk2di6dy6q4xd0jz3a418khabvf6dvsongb7o85yfiqna3b",
  "ctz3z1aydlpg4e23p7yxa2newsga3oraop9xwm13d444nbmf3gf2lbrusyvptk0k", "c29e5vfhfuom2zfm9uwzaf7uup98i8cj3dxoghiypvx44y8ellb0xnioim4zj7uf",
  "ipnhj3er2obxq1f047inbfcuj469qtvkx4d6c23wx87y4d07jimnjtjoeedzh6j8", "cfnqbbujepu4g81wd6x4q1db99ord657nhiqo68ylqgthuwmwk0wu0b4kmgp2huf",
  "e23gqs6r445cf7v5x16sf5j8qury1p9jsm9fnt7nyfbklpu5hyh0k38mx3w4bhqo", "a7url35hkpvsvb8o7e46au81uijpxeewayghjqbpa0lv386cyuo6mprrhckxa1h5",
  "fr51u79al4xdcd084rndacf0swp61m6o3fktfydk35geifmuun0ydxxis7thfymu", "dkxqgfx1937wacrh79bi16ie2kxpdkfj1zizg36tim8ubeujp75cvd5nuuonba5w",
  "byhee0gzsewnkjonghtel0bmu54qsldluzxzvr8zk4xw1in16ht1603jgcwnmm6v", "hc6axuhtpsxx8qlw4kub7c6z2mnasikil4ppy93udg7yx4n9fme96i02t5at30b4",
  "blrkid5c2l0q4d0nycym43649sokv1x7zv9yz31q909p6s1zy5rj6n4zkj69tnx5", "ipnhj3ezgpxpxmpso17hbwe7gri7a9wru9y2ajjpgszj75jtkbisubzroptimgd3",
  "cfj2naa0cvienh632cykiu5sjgxfc4guqvarxvmf3jgzot99g0ai2qx8lz9ebefo"
  };
(* the first strip: {state, colour of the cell to its west} -> {next state, excess of the position sum} *)
pin = <|{16, 0} -> {24, 0}, {16, 1} -> {25, 0}, {20, 0} -> {22, 0}, {20, 1} -> {23, 0}, {21, 0} -> {21, 0},
   {21, 1} -> {20, 0}, {22, 0} -> {21, 1}, {22, 1} -> {20, 1}, {23, 0} -> {20, 2}, {23, 1} -> {16, 0},
   {24, 0} -> {20, 1}, {24, 1} -> {21, 1}, {25, 0} -> {23, 1}, {25, 1} -> {22, 1}|>;
(* the correctors: a loop of nine states that takes 0, 1 or 2 off the sum at its first move *)
loop = {{31992062, 21259540, 24034743, 17469584, 26933753, 23219846, 20443850, 29642362, 19839890},
   {31992062, 21259538, 24034750, 17442064, 26967481, 24127630, 18378194, 28091486, 19644050},
   {31992062, 21253396, 24049079, 17442064, 26967481, 24127630, 18378194, 28091486, 19644050}};
(* the white and the black path through block k *)
path[0, k_] := Flatten[Table[{30100444, 20593235}, 8 + k]];
path[1, k_] := Join[{30100444, 24262983, 21980972, 24197607, 19654172, 31603507, 18303438, 27623218, 18688462},
   Flatten[Table[{27651698, 18688462}, k]], {27651698, 20466652, 31781447, 22748652, 21148963, 23500276, 20771111}];
play[b_] := Module[{inner, outer, x = Last[truth], loops = {0, 0, 1, 1, 0, 0, 0, 1, 2}, u, p, s, w},
   inner = Append[Join @@ MapIndexed[path[#1, #2[[1]] - 1] &, b], 30100444];
   outer = Append[Join @@ MapIndexed[path[1 - #1, #2[[1]] - 1] &, b], 30100444];
   Join[truth, Table[
     If[t < 508, w = entry[[t - 480]],
      u = t - 508;
      p = pin[{Mod[BitShiftRight[x, t - 198], 32], BitGet[x, t - 199]}];
      loops[[Mod[u, 9] + 1]] = p[[2]];
      s = Table[loop[[loops[[j + 1]] + 1, Mod[u + 1 - j, 9] + 1]], {j, 0, 8}];
      s = Join[s[[;; 6]], {outer, inner, inner, outer}[[All, u + 2]], s[[7 ;;]]];
      w = p[[1]] + 32 FromDigits[Reverse[s], 2^25]];
     x = With[{y = step[x]}, y + 2^(t - 197) (w - Mod[BitShiftRight[y, t - 197], 2^330])],
     {t, 481, 506 + Length[inner]}]]];
centre[h_] := MapIndexed[BitGet[#1, #2[[1]] - 1] &, h];
```

We play it for four sequences: only zeros, only ones, zeros and ones in turn, and the indicator of the primes. Each step is tested directly against the rule. All four histories pass, and their records agree at all 832 ticks.

```wl
choices = {ConstantArray[0, 12], ConstantArray[1, 12], Table[Mod[k, 2], {k, 12}], Table[Boole[PrimeQ[k]], {k, 12}]};
histories = play /@ choices;
records = Table[record[h[[t + 1]], h[[t + 2]], t], {h, histories}, {t, 0, Length[h] - 2}];
legal[h_] := AllTrue[Range[481, Length[h] - 2], Function[t, With[{o = 2 h[[t + 1]], y = h[[t + 2]], z = step[h[[t + 1]]]},
     With[{wrong = BitXor[y, z], s = BitAnd[o, y]},
      BitAnd[wrong, o, (2^330 - 1) 2^(t - 197)] == wrong && BitAnd[s, 2 s] == 0 && tally[y, t] == tally[z, t]]]]];
{legal /@ histories, SameQ @@ records, Dimensions[records]}
```

The picture shows the cells from $-43$ to $56$ at ticks 500 to 620 in the first two histories. Orange cells break the rule. The dark ones are black and should be white, and the light ones are white and should be black.
The blue lines enclose the centre column.

```wl
view[h_, t_] := With[{x = h[[t + 1]], z = step[h[[t]]]}, Table[BitGet[x, i + t] + 2 BitXor[BitGet[x, i + t], BitGet[z, i + t]], {i, -43, 56}]];
GraphicsRow[Table[ArrayPlot[Table[view[h, t], {t, 500, 620}], PlotRange -> {{1, 121}, {1, 100}}, Mesh -> False,
   ColorRules -> {0 -> White, 1 -> GrayLevel[0.3], 2 -> RGBColor[1, 0.8, 0.55], 3 -> RGBColor[0.85, 0.35, 0.05]},
   Epilog -> {Blue, Line[{{43, 0}, {43, 121}, {44, 121}, {44, 0}, {43, 0}}]}, Background -> White], {h, histories[[{1, 2}]]}], ImageSize -> 760]
```

## Why it works

If a cell is black, the rule ignores the cell to its east. Cut the interval into a strip of 5 cells and thirteen strips of 25 cells, and keep the eastern cell of each strip black at all times.
Then what the rule gives for a strip depends only on the strip and on the cell to its west. For every strip but the first that cell is black too, so these strips run independently of each other.

* **The first strip** meets whatever comes from the west. It has seven states. For each of them, and each colour of the cell outside, there is a move with the right number of black cells and a position sum that is 0, 1 or 2 too large.
* **Nine strips** correct this. Each runs through a loop of nine ticks. The first move of a loop can take 0, 1 or 2 off the sum, and the other moves are exact. At each tick one of the nine starts its loop afresh.
* **Four strips** carry the choices. They begin at the cells $-43$, $-18$, $7$ and $32$, and the centre lies in the second. In each block two of them follow the white path and two the black path, both from one common state back to it. On the white path the cell in the place of the centre stays white. On the black path the strip goes to a cycle of two states in which this cell is black, stays there for $2k$ ticks, and returns.

If $b_k = 1$, the strips at $-18$ and $7$ take the black path and the outer two the white one. If $b_k = 0$, they change places. Since $-18 + 7 = -43 + 32$, every event has the same number of cells and the same sum of
positions in both cases. So the record does not show which pair holds the centre.

## The densities

For density $a/q$ let $b_k = 1$ when the remainder of $k \cdot a$ on division by $q$ is at least $q - a$. The number of black cells then stays within a fixed multiple of the number of blocks from its target,
while the number of ticks grows like the square of the number of blocks. So the density is $a/q$.

In a block with $b_k = 1$ the centre shows $4 + 2k$ black cells in a row and then a white one. Such blocks never stop and these runs get longer, so the centre is not eventually periodic.

The first cell confirms that the centres of the four histories are as stated. The second follows three densities for 25,000 ticks. The approach is slow, because each block with $b_k = 1$ has eight white ticks and the first blocks are short.

```wl
word[k_] := Table[Boole[j == 2 || 6 <= j <= 9 + 2 k || j == 11 + 2 k || j >= 14 + 2 k], {j, 0, 15 + 2 k}];
blocks[b_] := Join @@ MapIndexed[#1 word[#2[[1]] - 1] &, b];
Table[centre[histories[[n]]][[509 ;; -2]] === blocks[choices[[n]]], {n, 4}]
```

```wl
visits[a_, q_, n_] := Table[Boole[Mod[k a, q] + a >= q], {k, 0, n}];
share[a_, q_] := With[{f = Join[centre[histories[[1]]][[;; 508]], blocks[visits[a, q, 150]]]}, Accumulate[f]/Range[Length[f]]];
ListLinePlot[Table[share[a[[1]], a[[2]]][[500 ;; ;; 20]], {a, {{4, 5}, {1, 2}, {1, 5}}}], DataRange -> {500, 508 + 151 166},
  GridLines -> {None, {1/5, 1/2, 4/5}}, PlotRange -> {0, 1}, PlotLegends -> {"4/5", "1/2", "1/5"},
  AxesLabel -> {"tick", "share of black"}, ImageSize -> 420]
```

Other sequences give irrational densities, or a share of black cells that never settles. Both follow from `one_record`, but we have not written them in Lean.

## Computed, not proved in Lean

Larger finite tables, checked by a second program, together with a proof by hand give more.

* The number of black cells and the sum of their positions can be right in each strip separately, in an interval of 126 cells, after 179 genuine ticks. There one fixed record fits every limiting density from 0 to 1, and also a centre whose density has no limit. A second fixed record fits an eventually periodic centre and an aperiodic one, both of density one half.
* For any two infinite sequences of colours there are two histories that share a record and whose centres show these sequences from tick 193 on. That record may depend on the two sequences.
* For one given sequence an interval of 48 cells is enough, and the first wrong cell can come after 1,088,683 genuine ticks.

The tables, the programs and the proof are in [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/half/residues/pin).

## What is not claimed

These histories break the rule. Nothing here says what the true centre column does, and both problems remain open.

All these histories share one record, but we do not claim that it is the record of the true pattern. The true record, or some property of it, may still settle the questions.

The tests see only totals over a row. In the true pattern a black cell never survives beside a black cell to its west. A test that looks at these two cells together finds every wrong survivor at once.

We do not know whether such histories exist when the sum of the squares of the positions must be right too, or when the first wrong cell must come after an arbitrary given tick.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. It uses the kit's own definitions for the evolution, the packed rows, the strips, the sums and the density one half.

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

{LEAN_IMPORT_CELL}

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

## References

* [Rule30Realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Realization.lean) is the nearest earlier result in the kit: some first row reaches any centre column, with the rule kept. Here the first row is the single black cell, and the rule is relaxed.
* Mateo Molina with Gemini and GPT, [R30-20261231-4816f2](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261231-4816f2): a history of the single black cell that is wrong in one column only and has a periodic centre. It tests no totals.
* Mateo Molina with Gemini and GPT, [R30-20261227-62c31a](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-62c31a): other false histories of the single black cell, each breaking one of the eight cases of the rule.
* Harry Wade, MinimalSelfBuilder and Codex, [R30-20261231-4577be](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261231-4577be): local readings do what totals cannot. Colour changes at the sites 1, 2 and 3 and one remembered bit recover the true centre.
* David Condrey, `Rule30P2Bridge`, and G.P.J.W. Quint with Gemini, `Rule30LeftAntiPeriod` and `Rule30ParametricStripCertificates`, in the kit, for sums, counts and strips. The packed rows are from `Rule30Window`.
* Gareth Herbert, GPT, Claude and Gemini, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/half/residues/pin).
