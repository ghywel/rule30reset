# An effective deadline for a disagreement between triangle counts

Start Rule 30 from the single black cell. In the nine columns from $-4$ through $4$, record the seven indicators of a horizontal $000$ centred from $-3$ through $3$. Each occurrence has a white tip on the next row.

Fix any lag $P>0$ and starting tick $T\ge4$. Write $D=\max(P,10)$. **At some tick in the range**

$$
T\le t<65{,}536\,(T+78{,}000+2D)
$$

**the seven indicators at $t$ differ from the indicators at $t+P$.** The same deadline forces a difference in at least one of the seven unweighted window counts whose values recover these indicators. It places a bound on the time to detect disagreement even when the changed midpoint is unknown. The separate, much shorter $[T,4T+15]$ deadline guarantees a triangle occurrence. [Window counts](WindowCounts.lean) · [Occurrence deadline](../band/seven-site.md)

### Finite graph facts used

The full two-history replay compares two nine-bit words with identical lists of $000$ offsets. Coordinates increase from west to east in its string representation. Each layer may choose either bit at either boundary on each tick. Every physical $P$-shifted comparison whose observations agree therefore follows edges of this graph. At the western pair, the replay reads one of $00,01,1*$. This records the western bit and the OR of both bits. [Full replay](../band/product_replay.py)

The replay reports 78,000 vertices and 16 strongly connected components containing a directed cycle. Its component output gives the following data for the western pair.

| Number of components | Property throughout the component |
|---:|---|
| 2 | The first layer's western mask is constant. |
| 3 | The first layer's western mask is a function of the cyclic phase modulo 2. |
| 8 | The first layer's western mask is a function of the cyclic phase modulo 5. |
| 2 | The first layer's western mask is a function of the cyclic phase modulo 10. |
| 1 | The two layers' western masks agree at every vertex (992 vertices). |

The phase assertion applies along **finite** paths in a component as well. The replay uses shortest-path depths from a chosen root. Its modulus divides $\mathrm{depth}(v)+1-\mathrm{depth}(w)$ for every internal edge $v\to w$, and it checks the mask on every vertex of each phase.

### A finite visit to one component

Suppose agreement of the seven indicators continues while the product path visits one cyclic component on the consecutive ticks $[u,v]$, with $u\ge T$. Write $S(t)$ for the western mask on the actual row, at columns $-4,-3$. In the first 15 components choose the corresponding phase modulus $d\in\{1,2,5,10\}$. In the remaining component choose $d=P$, since the second layer is the actual row $P$ ticks later. In either case $1\le d\le D$ and

$$
S(r)=S(r+d)\qquad (u\le r,\ r+d\le v).
$$

Set $m=u+d-4\ge0$. If $v\ge 2u+2D$, the displayed equalities hold for every $r=u,\ldots,u+m$, because $u+m+d=2u+2d-4\le v$. This gives identical western-cell readings through offset $m$ and identical OR readings through offset $m-1$ at the two starting ticks $u$ and $u+d$. Finite masked Jen forbids those windows because column $-4-m=-(u+d)$ is the black left edge of the later row and is white in the earlier row. Thus $v<2u+2D$, so the next tick after this component visit is at most $2u+2D$. [Kit finite masked Jen, theorem `window_jen_col`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b4c813f/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean)

### The total time budget

An observed path cannot re-enter a strongly connected component after leaving it. It can therefore use the map $u\mapsto2u+2D$ at most 16 times. Every remaining component consists of a single vertex without a self-loop, so each costs just one tick, with at most 78,000 such ticks in all. Moving a one-tick cost before a doubling only increases the upper bound. If the observations agree throughout $[T,B)$, the first tick after this path therefore satisfies

$$
B\le2^{16}(T+78{,}000+2D)-2D.
$$

Taking $B=2^{16}(T+78{,}000+2D)$ gives the claimed disagreement. Reapplying the bound gives arbitrarily many disjoint comparison windows for each fixed lag. This is a hand deduction from the full product replay and the kit's kernel-checked finite-window theorem. Its constants have not been optimized or independently encoded in Lean.
