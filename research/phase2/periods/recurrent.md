# Which two-run clocks can survive an open eastern strip?

Independent numerical checks for R259–260. A pair `(b,q)` means that the
column eventually repeats **b black ticks and q white ticks**, up to rotation.
The transient can be arbitrarily long. Each result concerns one word of length
`b+q`. Other primitive words of that length remain separate questions.

## What was already excluded?

[Dyer's classification](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-cacfbd)
leaves a set `TwoRunR` of 81 exceptions to that theorem. For b from 1 through 8,
q ranges from 1 through 8, 7, 14, 6, 7, 13, 11, 15 respectively. Six words
inside that set already have the following exclusions for the single-seed centre.

| Pair | First successful width here | Prior source |
| --- | ---: | --- |
| (1,7) | 12 | [MixedGapClocks, seven_white_one_black](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30MixedGapClocks.lean#L158) |
| (2,6) | 6 | [StripCertificates, not_eventually_00000011](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30StripCertificates.lean#L749) |
| (6,2) | 33 | [Molina, 19,338-leaf ladder](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261205-2d9631) |
| (7,1) | 5 | [StripCertificates, not_eventually_01111111](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30StripCertificates.lean#L403) |
| (8,2) | 8 | [StripCertificateTable, entry (10,255,8,4)](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30StripCertificateTable.lean#L55) |
| (8,4) | 20 | [Condrey's computation](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-38ce9e), [Molina's 4,276-leaf ladder](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261205-2d9631) |

The enlarged portal tables of [87](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261023-7a9ed3),
[48](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261029-5e2b66)
and [80](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261029-f7ace9)
words have empty intersection with these 81, reading each word cyclically.
[Molina's improved padding bounds](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261209-abc95d)
also leave the five cases below untouched. I checked the submitted tables and
statements, the kit at `336d661`, and the portal index and open kit PRs on
19 December 2026. These checks do not establish priority or replay the portal
submissions locally.

## Five further exclusions by computation

The third column is the first width where every infinite strip walk has
eventually periodic output. The fourth counts vertices in variable components
one width earlier. The last column records the least mask periods, in ticks,
of all components discarded as periodic over the whole run.

| (b,q) | Clock length | Width | Prior variable vertices | Mask periods |
| --- | ---: | ---: | ---: | --- |
| (7,4) | 11 | 45 | 28,869 | 11, 77, 187 |
| (7,8) | 15 | 37 | 110,867 | 15, 45, 60, 90, 105 |
| (7,9) | 16 | 59 | 44,345 | 16, 32, 64, 96, 112, 160 |
| (3,14) | 17 | 50 | 49,478 | 17, 34, 51, 136 |
| (7,11) | 18 | 33 | 7,253 | 18, 54, 72, 90 |

Together with Dyer's ranges for
[three blacks](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261123-2b846f)
and [seven blacks](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261123-9c655c),
these computations give every q ≥ 14 for b = 3 and every q ≥ 11 for b = 7,
plus q = 4, 8, 9 for b = 7. The six prior and five further exclusions leave
at most 70 of the 81 for the seed. The five checks here are reproducible
finite computations. They have no Lean certificate in this audit.

## Why the test works

After the transient the proposed column supplies a periodic clock `c`.
A vertex records the phase and the next k cells to the east. Update those
cells by Rule 30, allowing either exterior eastern bit at **every** tick.
The vertex output is `c OR first eastern cell`, so only white phases can
carry information about the neighbour. Any true evolution gives a walk.
Every infinite walk eventually stays in one cyclic strongly connected
component (SCC), since a finite graph cannot return to an SCC it has left.
If each SCC forces periodic output, this contradicts
[finite masked Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean#L65)
for any initial row with a leftmost black cell. The contradiction permits
different periods and different output streams on different SCCs.

**Full graph.** [recurrent.cpp](recurrent.cpp) rebuilds all `(b+q) 2^k`
vertices at each width. It uses Tarjan's algorithm. In each cyclic SCC
take the gcd g of `depth(v) + 1 - depth(w)` over internal edges v → w.
The sum around any circuit is its length. Conversely, joining a path back
to the root of this SCC to the two tree paths to w (one via v) realizes
each difference as a difference of closed walk lengths. Thus g is the
gcd of circuit lengths. Depth mod g increases by one per edge. A component
locks precisely when the label is constant within each residue class.

**Integer rows.** [physical.py](physical.py) reverses the bit order of
the full-graph checker and starts the drive on black, unlike the white-first
lift. It rebuilds edges by whole-row shifts and OR/XOR, finds SCCs by
Kosaraju's algorithm and picks any cycle in each cyclic SCC. Compute the
least period d of its label word. Starting at the cycle base, propagate
offsets mod d along all edges, requiring a unique offset and the indicated
label at every vertex. Success forces output to repeat that cycle word.

For necessity, suppose every two equal-length closed walks based there
spell the same labels. Repeat any such walk and the chosen cycle to a
common length. The walk must follow the repeated cycle labels and its
length must be a multiple of d. Append the same return path to any two
paths ending at one vertex. Their lengths are equal mod d and their labels
agree with the cycle at that offset. This proves the offset test, and d
divides g, proving the full-graph test too. If either test fails there are
two different equal-length closed labels. Concatenating the walks according
to a non-eventually-periodic binary sequence yields non-eventually-periodic
strip output, by sampling a differing offset. Such a walk may fail to
extend to the full east.

**Widening.** Deleting the easternmost bit sends edges to edges and leaves
the output unchanged at positive widths. A cyclic SCC therefore projects
inside a cyclic SCC one width down. A variable SCC must project inside a
variable one, since periodicity would be inherited. Starting with all rows
at width one, it suffices to append both bits to every surviving vertex.
All internal paths of any variable SCC are retained. Hence the surviving
counts equal the full-graph counts. The kit's
[layered strip certificates](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30LayeredStripCertificates.lean)
already exploit discarding periodic components at multiple widths.

## Replay

From this directory, with C++17 and Python 3, run

```sh
c++ -std=c++17 -O3 recurrent.cpp -o /tmp/r30-recurrent
/tmp/r30-recurrent > /tmp/recurrent.csv
/tmp/r30-recurrent 111111110000 19 20 > /tmp/recurrent20.csv
python3 physical.py > /tmp/physical.csv
for f in recurrent recurrent20 physical; do cmp "/tmp/$f.csv" "data/$f.csv"; done
```

The two counts `variable_vertices` and `variable_components` agree with
[pairs.txt](data/pairs.txt) and [deep.txt](data/deep.txt) at all 972 full
graphs (81 pairs × widths 1 to 12), both additional full graphs and all 224
integer-row widths. Rotate to white first when matching the keys. Once a
line ends in `0:0`, every greater width has the same zero counts.

[recurrent20.csv](data/recurrent20.csv) illustrates why the distinction
between components matters. For (8,4) there are 272 variable vertices at
width 19 and none at 20. Yet at 20 two recurrent outputs still disagree
at phase 8, the first white tick (mask 256, counting from zero).
[physical.csv](data/physical.csv) lists newly locked SCCs at each step as
`period:count`. Its largest level has 221,734 candidate phase-row pairs.
