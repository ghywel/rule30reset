---
Template: ComputationalEssay
Name: The shortest black prefix for forcing any centred patch in Rule 30
Author: {AUTHORS}
Date: 2026-12-21
Description: Why adjacent radii share a minimum and how a single target can defeat all shorter black prefixes.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, forcing word, black wall, spatial reconstruction]
Sources: ["[A centre word forces any row patch](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261221-9ddd2b)", "[Black pulses and the moving wall](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30PulseRelay.lean)", "[The eight-tick shield](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30WesternReferences.lean)", "[A refined simultaneous wall bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a16b1e768e35867eb71fd802db68c8dd2e/lean/Ruliology/CellularAutomata/Rule30WallPotential.lean)"]
---

## How many black ticks are necessary?

Start at tick zero in any Rule 30 row. Read $K$ black cells down column zero, followed by a word of $2j+1$ bits. Halfway through that word, at tick $K+j$, look across the $2j+1$ cells from site $-j$ to site $j$. Can we choose the word so that those cells show a prescribed picture, whatever the initial row?

The answer must work for every target picture. Each target can have its own word. We count only the prescribed black prefix, so the free word may itself start with black. Every word is attainable. The kit's `Rule30Realization` lets us prescribe the centre trace together with any initial row strictly to its east, by choosing the west.

The earlier `Rule30ForcingWords` proves that $7m+2$ black ticks suffice when $m$ is the ceiling of $j/2$. We find the exact minimum. Even if we do not require the words for different targets to use a common decoding procedure, one target at each radius needs the full minimum (`worst_target`).

## A failure at seven ticks

Black is 1 and white is 0. Rule 30 sets each child to its left parent XOR the OR of the other two. Hold the centre black for seven ticks. Compare two possible eastern halves. One begins with `01` repeated forever. The other has black cells only at sites 1, 2 and 5, the witness from `Rule30PulseRelay.exact_first_relay`.

The next cell displays the eastern halves at tick seven and the new eastern neighbour for each choice of the first free reading. Bit zero of an integer represents site 1. A finite alternating word long enough for the calculation stands in for the infinite stripe.

```wl
eastTick[x_, b_] := BitXor[2 x + b, BitOr[x, BitShiftRight[x]]];
drive[x_, n_] := Nest[eastTick[#, 1] &, x, n];
prefix[x_, w_] := StringJoin[ToString /@ Reverse[IntegerDigits[Mod[x, 2^w], 2, w]]];
starts = {Sum[2^(2 i + 1), {i, 0, 11}], 19};
Grid[Prepend[Table[With[{x = drive[e, 7]},
   {prefix[e, 8], prefix[x, 8], Mod[eastTick[x, 0], 2], Mod[eastTick[x, 1], 2]}],
   {e, starts}], {"initial east", "east at 7", "+1 if 0", "+1 if 1"}], Frame -> All]
```

At tick seven one east starts with `01` and the other with `00`. Their ORs differ. For either choice of the centre bit the two children at site 1 differ. At radius one this already defeats every three-bit code. Eight ticks suffice because the shield of `Rule30WesternReferences` guarantees the OR is then 1 and the next east bit at site 2 is black. The first pair need not yet be `01`.

## One new deadline per pair of radii

Write $H(m)$ for the least number of black ticks that guarantee $m$ consecutive `01` pairs starting at site 1, simultaneously, for every initial east. Once the first `01` is present it stays there under black drive. Its black cell drives the next pair. The kit's `Rule30FiniteBlackRuns.black_shield` gives $H(m)$ at most $9m$.

Radius zero needs no prefix. For $m$ positive, radii $2m-1$ and $2m$ share the minimum $C(m)$ (`paired_radii`). Start with $C(1)=8$. For $m$ at least two,

$$C(m)=\max\{C(m-1),\ H(m)-2(m-1)\}.$$

To see why the time credit is $2(m-1)$, start a new clock at the first free centre reading. At offset $t$ that reading can have reached site $t$, but no further. Call the cells at sites $t+1$ and $t+2$ at that tick $b$ and $c$. For each offset from zero through $j-1$ the boundary requirements are as follows.

* At zero we need only the OR of $b$ and $c$ to be 1.
* At odd offsets we need $b=1$.
* At positive even offsets we need the pair $bc=01$.

These bits are still outside the influence of the free word. To test them we may continue the black drive. At offset $2r$ for positive $r$, pair $r+1$ must already be in place. Its right cell remains black one tick later because its left neighbour is white. This supplies the next odd offset for free. The earlier pairs have already locked under continued black drive. The condition at $2r$ is therefore exactly $H(r+1)$ at most $K+2r$. We retain the maximum over all earlier deadlines. In the values computed so far the last deadline always wins. For every $m$ from 2 through 30, that is through radius 60, $H(m)$ is at least $H(m-1)+6$. Whether it wins for every $m$ is open.

For example, the next cell checks one east that attains all four of the first bounds $9m$. At each displayed earlier tick the last pair is still wrong. The universal upper bound proves the indicated times are exact. The final column gives the minimum black prefix.

```wl
initialEast = 16^^abe25190bc5;
h = Table[First[Select[Range[0, 9 m],
    prefix[drive[initialEast, #], 2 m] == StringRepeat["01", m] &]], {m, 1, 4}];
costs = FoldList[Max, 8, Table[h[[m]] - 2 (m - 1), {m, 2, 4}]];
Grid[Prepend[Table[{2 m - 1, 2 m, prefix[drive[initialEast, h[[m]] - 1], 2 m],
    prefix[drive[initialEast, h[[m]]], 2 m], h[[m]], costs[[m]]}, {m, 1, 4}],
    {"odd radius", "even radius", "one tick early", "on time", "H", "minimum"}], Frame -> All]
```

Three pairs take 27 ticks in the worst case. The third pair first matters four ticks after the prefix. Thus radii 5 and 6 need just 23 prescribed black readings.

## Why cancellation cannot defeat the test

Under the stated boundary conditions, the first $j+1$ free readings and the cells at sites $0$ through $j$ at tick $K+j$ determine each other. At each step the furthest child uses the external OR. Its neighbour may use $b$ separately. The middle reading gives site 0. With this half of the picture fixed, the remaining $j$ readings and the $j$ western cells determine each other. Moving west, the child and the middle and right parents recover the left parent by XOR. This gives the full correspondence (`agree_edge`). The same code works whenever the moving boundary has the required values, even without the black prefix (`code_edge`).

For example, after eight black ticks at radius one, the free words `000` and `001` give the patches `101` and `001` respectively, read from west to east. They agree at sites 0 and 1. The last reading distinguishes the western cells.

Necessity is more delicate. Two defects might cancel for a particular word. Compare a possible east with the alternating reference, prescribing a common centre trace. Suppose that for **every** choice of the free word the final eastern patches agree. We can then move back by one tick across the entire family of words.

1. The old centre is known. Work outwards. If the old cells at site $i$ agree, agreement of the children at $i+1$ gives agreement of the OR of the old cells at $i+1$ and $i+2$.
2. At old offset $t$, for $i<t$, toggle the free centre reading at offset $t-i-1$. By left permutivity it flips site $i+1$ and cannot yet affect $i+2$. The OR changes exactly when $i+2$ is white. Thus both histories agree at $i+2$.
3. If that cell is white the original OR gives site $i+1$. If it is black the child at $i+2$ is the complement of site $i+1$. Either way the two histories agree at $i+1$ too.

Continue through the last available child. This recovers the outer OR and, at positive offsets, the first outer bit. Repeating the argument gives precisely the three requirements above (`necessary`). Hence even determining the eastern half has the same threshold (`sharp_east`).

## Why choosing different codes cannot help

Suppose only that each target has some forcing code after $K$ black ticks. Take an arbitrary free word $w$ and realize it after a longer black run of length $L$ known to give a bijection. Call the resulting picture $T$. Suppose the proposed code for $T$ after $K$ black ticks is $v$.

Realize $v$ after $L$ black ticks too. The last $K$ black ticks of that run already force $T$ when followed by $v$. Since the map at $L$ is one-to-one, $v$ must equal $w$ on the $2j+1$ readings. So every free word already determines its patch at the shorter length (`forces_iff`).

At one tick below the minimum, some target must therefore have no forcing code. A code working for that target at any shorter length would also work here by looking at the last part of the black run. This proves the single-target obstruction. At and above the minimum each target has one code that works for all sufficient lengths (`uniform`).

## Computing the minimum

At trial time $n$ the first $2m$ eastern cells depend on just $2m+n$ initial eastern cells and the prescribed drive. The executable `wallCheck` tests all these finite words. Searching through $9m$ ticks terminates (`wallCheck_iff`, `H_le_iff`). The search can be exponential.

The converse also works for proposed bounds. For any nondecreasing prefix budget, `budget_iff` gives its exact test in terms of the kit's `Builds` statement. Allow at least eight ticks for the first pair of radii. For every subsequent pair add back the two ticks per preceding pair before testing the wall bound. For example, the kit's `Rule30WallPotential.Refined.builds` fixes $k$ pairs within the integer part of $(108k+61)/13$ ticks. It gives a prefix of at most the integer part of $(82m+87)/13$. The proof here does not depend on that bound.

The question is about black prefixes followed by exactly $2j+1$ readings. Other prefix patterns and the occurrence of any of these words on the single seed remain separate questions.

## Proof in Lean

The portal verifier predates `Rule30ForcingWords` and `Rule30PulseRelay`. The file includes the earlier forcing-word proof, the simultaneous wall interface and a direct check of the seven-tick witness. The catalogue version imports the earlier modules and uses the existing first-relay witness.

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
