# Spatial restrictions near the upper density corner

Proposed strengthening of S25, using S9's loss on six cells. For a Rule 30 history, let $C_j(n)$ count black cells at $j$ during ticks $0,\ldots,n-1$, and let $A_j(n)$ count horizontal $10$'s at the bond $(j,j+1)$ during those ticks. Write

$$D_j(n)=6n+3A_j(n)-8C_j(n).$$

S9 gives $D_j(n)\ge-6$ on all histories and logarithmic growth on the single seed. S25 showed that if the deficit stays bounded above, the whole western half eventually matches one phase of a specific film of period ten and width 155. S26 gives realization of each frequency pair at one bond for arbitrary prescribed initial eastern data. Here we ask what happens at *other* bonds if the upper corner $(9/10,2/5)$ is merely approached, even along a subsequence.

## A positive linear margin on any two incompatible bonds

If $31\nmid d$, then on every ordinary history and at every starting time, each interval of $d+17$ ticks has a positive S9 loss at $j$ or $j-d$. In particular,

$$D_j(n)+D_{j-d}(n)+12\ \ge\ \left\lfloor\frac{n}{d+17}\right\rfloor.$$

This is unconditional on the singleton. On a common cofinal sequence of horizons, all bonds with $D_j(n)/n\to0$ must lie in one spatial residue class modulo 31. In particular, among 31 consecutive sites at most one can approach that corner along the same subsequence. The modulus is sharp on unrestricted histories. In the S25 film a displacement of 31 columns reproduces the observing pair two ticks later, so all the bonds in that residue class attain the corner simultaneously. This is compatible with S25's 155 for a return at **equal** time phase. The displayed coefficient is an explicit lower bound.

## Transport of frequencies, including the prize centre

For the prize centre and its immediate eastern neighbour this already gives a single-seed conclusion at *every* horizon: at least one of the two deficits is at least $(\lfloor n/18\rfloor-12)/2$. Thus the two sites cannot both spend the same long observation intervals arbitrarily close to the upper corner in average deficit. No assumption about existence of limits is needed for this finite test.

For fixed $d\ge0$ and any Boolean function $g(c,r)$ of the observed pair, let $b_g(d)$ be its count in the ten ticks of S25's film at depth $d$. Let $G_{j-d}(n)$ count $g$ on the actual bond $(j-d,j-d+1)$. The finite error bound is

$$
\left|10 G_{j-d}(n)-n b_g(d)\right|
 \le 10(d+18)\{D_j(n+d+18)+6\}+130 .
$$

Consequently if $D_j(n_k)/n_k\to0$ on *any* sequence $n_k\to\infty$, then $G_{j-d}(n_k)/n_k\to b_g(d)/10$ for every fixed $d$ and every $g$. A finite shift in the horizon changes $D$ by a bounded amount. Already at $d=1$ the forced rates for black and run-end counts are $1/5$ and $1/10$. At the site immediately to the right of the observation, black has rate $1/2$; this last implication also follows from S9's fall-count identity. More generally, the frequency of **each finite western space-time pattern** converges along that subsequence to its frequency under uniform choice of the ten phases.

For the single seed take $j=+d$ so the transported black count is at the prize centre. Put $b_d=b_g(d)$ for $g(c,r)=c$. The black counts for depths 0 through 30 are

```text
9 2 8 1 7 4 7 2 8 4 6 2 4 6 5 5 6 6 5 4 3 6 4 6 6 3 7 5 6 4 5
```

The counts repeat with period 31 by the film glide. Two distinct prize statements follow from the finite inequality.

* If $D_d(n)=o(n)$ for one fixed $d$ congruent to **14, 15, 18, 27 or 30 modulo 31**, the centre has limiting black density $1/2$. These five classes are precisely the ones with $b_d=5$.
* If the centre has limiting black density $1/2$, each fixed eastern site must obey $\liminf D_d(n)/n\ge |5-b_d|/[10(d+18)]$. For example the necessary linear lower bound at site $+1$ is $3/190$ in the limit inferior. At the other 25 non-half residues the bound is also strictly positive. No assertion is made that a prescribed site of the actual seed approaches the upper corner.

## Why a small deficit controls whole windows

S9's adjusted cumulative loss is nonnegative, integer-valued and nondecreasing. It differs from $D_j$ by the difference of two potentials taking values in $[0,6]$. S25 prunes the zero-loss graph four times. On a *finite* zero-loss interval of $n$ transitions, the surviving six-cell words from offsets 4 through $n-4$ satisfy the same phase rule. Propagating a pair of columns one step west uses that pair at the current tick and its first column at the next tick. Induction recovers the film at depth $d$ and time offset $4+k$ whenever $k+d+8\le n$, with one phase for the entire triangle.

If two bonds $d$ sites apart both have zero loss for $d+17$ ticks, the two triangles overlap on ten consecutive ticks at the western bond. The ten-tick pair at depth $d$ must return to the initial pair up to temporal phase. Checking the 155 explicit depths in the published film allows exactly multiples of 31. Summing the ensuing losses on disjoint intervals proves the linear margin.

For a rectangle containing all bonds from $j$ to $j-d$ and $h$ consecutive frames, let $L=d+h+8$. Among the first $n$ starts after tick 4, the number of rectangles incompatible with every phase is at most $L(D_j(n+L)+6)$. A failure requires a positive loss in its $L$-tick guard interval. The sliding intervals charge each loss at most $L$ times. This proves stability even for sparse, infinitely recurring slips. Applying the rectangle estimate to ten successive frames and averaging gives the stated quantitative observable bound. To read a general pattern on $h$ frames, apply the same estimate to $h+9$ frames. On a matching long rectangle the ten shorter starts see every phase once. Each failure changes that count by at most ten, and the ends cost a bounded number of starts.

## Sources, scope and replay

David Condrey's source observables and Quint's extension give the original count problem. S9 supplied the nonnegative edge losses and the singleton's logarithmic lower bounds. S25 supplied the extremal 155-column film and bounded-deficit rigidity. Its N25 carrying read already found the 31-column glide computationally. This revision uses that glide with a **finite** rigidity interval to obtain a quantitative spatial incompatibility on arbitrary histories and transport under sublinear deficits. The aggregate empirical statement gives no eventual phase alignment from sublinear loss. [S9](https://github.com/WolframInstitute/Rule30PrizeKit/pull/402) · [S25](https://github.com/WolframInstitute/Rule30PrizeKit/pull/441) · [N25 and the prior glide](../../../source-density/claudeIntel-i262-read.md) · [S26](https://github.com/WolframInstitute/Rule30PrizeKit/pull/442)

The proof is in [CornerSpacing.lean](CornerSpacing.lean), importing the merged core module `Ruliology.CellularAutomata.Rule30NineTenthsRing`. Use Lean 4.35.0 with the built kit's core library on `LEAN_PATH`. Compile the file to `CornerSpacing.olean` in a scratch directory on the same search path, then run stock `Check.lean` with `--claim partial` and the headlines `finite_film`, `compatible_glide`, `incompatible_loss`, `two_bond_margin`, `mismatch_budget`, `frequency_transport`, and `half_residues` in namespace `Rule30CornerSpacing`. All seven passed the stock kernel replay on 144 owned constants and standard axioms. The limit statements above follow by dividing the finite inequalities by $n$ and taking limits.
