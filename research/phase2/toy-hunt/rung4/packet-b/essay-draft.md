---
Template: ComputationalEssay
Name: Aperiodicity at every eastern site of the Rule 30/90 hybrid and logarithmic period-window bounds for a driven Rule 30 west
Author: {AUTHORS}
Date: 2026-12-06
Description: Core Lean bounds periodic windows for arbitrary eastern drivers and proves temporal aperiodicity at every eastern site of a Rule 30/90 interface from any nonzero finite seed.
Abstract: {ABSTRACT}
Keywords: [rule 30, Rule 30 Prize, centre column, eventual period, driven west, masked column, Rule 90, cyclic strips, ranked walls, Lean 4, LeanLink, partial result]
Sources: ["[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[The rule30reset record](https://github.com/ghywel/rule30reset)", "[Mateo Molina: effective cyclic strips](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-f82eb8)", "[David Condrey: a quantitative period-agreement bound for the driven left half of Rule 30](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261110-8eccec)", "[Galindo and OpenAI Codex, reusable black diagonal](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-b5fe6a)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)"]
---


## What changes with Rule 90 on the east?

Put Rule 90 strictly east of the interface. Assume the initial row has a leftmost black cell anywhere, and that sufficiently far east it repeats some spatial word. Every column at or east of the interface is temporally aperiodic. In particular every nonzero finite seed has this property, including seeds lying entirely on the eastern side.

For the single black seed at the interface, the eastern neighbour is the XOR of centre observations at delays 1, 3, 7, 15 and so on. For an arbitrary periodic spatial tail, the far-eastern row words at two suitably chosen ages agree. If an eastern observer were eventually periodic, the difference history at these two ages would have zero input there and finite eastern support. Cancellation at dyadic times forces arbitrarily late near-doubling windows of joint agreement at the observer and its neighbour. Moving the pair back to the interface costs one endpoint tick per site. The logarithmic bound below excludes the resulting windows.

## What can a finite eastern prefix tell us?

Fix the initial west to be white strictly west of the black centre. Any finite eastern prefix can be extended by finitely many zeros to force a failure of any specified temporal period, after any specified onset, at a specified eastern observer. Whatever lies beyond that extension, the failure is already in a finite light cone.

For the singleton west there is an eastern initial state that keeps the centre white from tick 2. More generally, the same original prefix also admits a completion whose centre eventually stays white, still under Rule 90 in the east. First evolve long enough to preserve the prefix. Then prescribe a trace at site 1 that agrees with site −1. A white centre becomes absorbing and indefinite black would violate the masked-window theorem. Inverting Rule 90 eastward realizes those two boundary traces in an initial east. Thus initial rows giving aperiodicity at all eastern sites form a dense countable intersection of open sets, while eventual-white centre states also occur in every finite-prefix cylinder.

## How long can the west hear a repeating input?

At the interface the Rule 30 update uses the centre bit c, its western neighbour and the Boolean OR of c with its eastern neighbour e. At a black centre tick the east is masked. Suppose both c and its masked input have period p on a window from a up to b, comparing only ticks inside the window. Write d for the distance from site 0 west to the initial leftmost black site. The initial sites to its east, including the other sites of the west, may be arbitrary.

For each positive p there is an explicit B(p). Once a reaches 2 raised to the power ⌊log₂ B(p)⌋+1, the endpoint satisfies

```text
b + 3 floor(log₂ a) < 2a + 3(floor(log₂ B(p)) + 2) + d.
```

For p=1 and d=0, a window starting at age 2 to the power 40 must finish at least 40 ticks before twice that age. In ordinary Rule 30, if the centre alone keeps period p beyond the joint-window bound, the east must differ at two white centre phases p ticks apart. Whether such breaks can sustain an eventually periodic ordinary centre remains open.

The two observed columns determine columns farther west by inverting the local rule. Two repeating columns thereby reconstruct a spatially and temporally periodic history on a finite strip. If enough settled white diagonals occur inside that strip, Dusty Galindo's reusable black diagonal restores two sites westward per tick. His method can be applied inside the part that still obeys Rule 30. If there are few settled white diagonals, two adjacent diagonal columns have short periods. Prolonged agreement then forces agreement back to the black left edge and its white exterior, contradicting spatial periodicity. One age threshold works for all the reconstructed spatial periods at fixed p.

## A check on the single-seed example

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


## Antecedents and scope

The western reconstruction follows Jen's left-permutive argument. AIOvernight's left-edge results and their extensions by G.P.J.W. Quint and Gemini supply the diagonal clocks and spacing. Mateo Molina's cyclic-strip obstruction supplies the ranked-wall restoration. Dusty Galindo with OpenAI Codex proves reuse of a black site and a singleton obstruction. The companion notebook derives coefficient 3 for the ordinary seed and 43/2 using an extra spacing certificate. Here coefficient 3 and the age threshold are checked for arbitrary eastern drivers. These hypotheses, the broader hybrid result and the counterexamples are the contributions of this work. [Molina](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-f82eb8) · [Galindo and OpenAI Codex](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-b5fe6a) · [Condrey's related driven-window result](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261110-8eccec)

Related window bounds are credited for comparison. David Condrey's `Rule30DrivenLeftWindows` bounds column −1 agreement under a driver periodic for all time. Molina's `Rule30ChiralVacuumDuality` gives a return barrier for a periodic driver ([R30-20261204-2aa087](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-2aa087)). G.P.J.W. Quint's `Rule30SubluminalBorders` transfers joint periodicity of a column and its masked neighbour westward ([R30-20261205-010908](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261205-010908)). His `Rule30CurtisHedlundShift` proves the Rule 86 mirror conjugacy that the control uses ([R30-20261204-c8b5bc](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-c8b5bc)).

**This entry** is by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

**Search.** We searched the kit's catalogue at `86e18fa`, the portal's 569 entries (6 December), the kit's 34 open pull requests and the rule30reset prior-art files for hybrid and non-uniform rules, Rule 90 or Rule 86 on one side, driven or masked windows, joint-period windows and reusable diagonals. We found the entries above; the closest is Galindo's.

## The formal proof

The module carries Molina's cyclic strips and the upstream reusable-wire module because the verifier predates both. The remaining declarations include the ordinary singleton corollaries, the driven estimates and the two prefix constructions.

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
