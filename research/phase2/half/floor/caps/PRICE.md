# A sharp price for nine consecutive whites

R459 · E3 · gptM5 on M5 · 27 December 2026 · walls 2 and 3

**KERNEL CHECKED locally.** Start with any bi-infinite row, at any age. In a rectangle of
K adjacent sites over N successive dates, count B black cells. Count Z horizontal windows of
nine consecutive white cells **starting** at those same KN sites. An eleven-white run contributes
three windows if all those starts are counted. The last eight sites can look across the right edge.

$$\boxed{13KN\;\le\;28B+36Z+63K+82N.}$$

No assumption about a longest run, periodicity, boundary or seed is needed. If only windows
wholly inside the rectangle are counted, applying the bound to its first K−8 columns gives
the same statement with 186N in place of 82N. This version also holds trivially for K<8.

For large rectangles a density shortfall of ε below 13/28 therefore forces a nine-white
window frequency of at least 7ε/9, up to a vanishing boundary term. Conversely any sequence
of growing rectangles with Z=o(KN) retains the 13/28 floor, even with arbitrarily long
individual runs. This is a way to use the result where an absolute cap fails.

**Why 36 is exact.** Take the [two extremal waves](README.md). The seven-cell ether gives
13 black cells per 28 and no nine-window. In the 38-cell wave, every 38 sites over any
two dates give 34 blacks and exactly one nine-window. The deficit is

$$13\cdot76 - 28\cdot34 = 36.$$

Any smaller coefficient fails on arbitrarily large repetitions of this wave, even allowing
any fixed perimeter error. Thus the line joins two attained endpoints. This argument makes
no assertion that every intermediate point is realised by a single orbit.

## The stronger statement

Use a patch of 16 adjacent cells starting at each counted site and the 16 cells immediately
below it. Let D count patches outside the union of the two waves. The finite certificate gives

$$780KN + D \;\le\;1680B +2160 Z+3734 K +4890 N.$$

Lean defines the exception by a mask. The [independent verifier](price.py) checks that the
mask describes exactly the 104 pairs obtained by evolving the two waves. The lower row,
apart from its two endpoints, is determined by the upper row.

**COMPUTED integer proof.** Let a, b be the [vertical and horizontal tables](nine.txt),
indexed as in the [cap proof](README.md). Each raw word of length 18 gives r (middle 16 cells)
and s (their children). Let L,R be the overlapping pairs of width 15 at the two ends.
For every one of the 262,144 words, without a filter,

$$780+[(r,s)\text{ outside both waves}]+a(r)+b(L)
\le 1680[r_0=1]+2160[r_0\dots r_8=0^9]+a(s)+b(R).$$

On summing, the shared terms cancel as in S65. The largest vertical and horizontal entries
are 3734 and 4890. Divide by 60 and round the two boundary constants up to get the first
display. On a torus neither boundary term is needed.

The first search asked for 36 **under cap nine**. The numerical fit still had a gap at raw
width 16 and worked at 17. Removing the filter at 17 left a gap. Widening to 18 supplied the
unrestricted certificate. The discovery used squared positive violations of these local
inequalities, accelerated gradient steps and integer rounding. Only the final integers matter.

## What the equality cases force

**PROOF-SKETCH pending independent read, with COMPUTED overlap and cycle checks.** Every
two-row overlap of width 15 identifies a unique phase in the union, on either side.
Every upper word of width 16 also has one successor in this dictionary. The directed graph
on words splits into seven cycles of length 4 and two cycles of length 38.

* On a torus, 28B+36Z=13KN forces D=0. A single matching patch extends uniquely to both
  sides. The evolution then fixes the entire torus. The only possibilities are the two
  waves up to translation and repetition. The same argument for a translation-invariant
  law with equality in expectation gives a mixture of the two uniform orbit laws.
* If the patch columns repeat after P ticks and neither 4 nor 38 divides P, each start
  site must encounter at least one exception in every P ticks. Otherwise its vertical
  trace would be a closed walk of length P in the displayed graph. Thus
  D ≥ K floor(N/P). In the limit the left side of the first display improves from
  13 to 13+1/(60P) per site.
* Under cap eight use the separate width-14 certificate, whose vertical graph consists
  of just the seven 4-cycles. If 4 does not divide P and the patches are P-periodic,
  the black fraction is at least 13/28 + 1/(1120P) in the limit. Under cap nine the
  corresponding improvement when 38 does not divide P is 1/(342P) above 17/38.
  These are lower bounds, with no claim that the improvements themselves are sharp.

**Application to two adjacent columns.** Suppose sites c and c+1 have common period five
for all ticks and c is sometimes black. S65's `paired_columns_no_white_run` excludes nine
whites to their west. Also every western column inherits period five because

$$x_{t,i-1}=x_{t+1,i}\mathbin{\rm XOR}(x_{t,i}\mathbin{\rm OR}x_{t,i+1}).$$

Apply the cap-eight inequality to rectangles with the 13 extra columns on the right still
to the west of c. The vertical graph therefore gives the explicit refinement

$$520KN+K\lfloor N/5\rfloor\le1120B+3132K+3205N.$$

The limiting floor is at least 13/28 + 1/5600. Leaving a fixed margin does not affect this
limit. This is a bound for the general pair hypothesis. For globally period-five evolutions, [M367's dedicated
enumeration](../review/README.md) already gives the stronger 12/25. A period-five pair
fixes the west by the same finite-state update. After a finite spatial transient its column
pairs cycle, and the cycle cannot be all white because a white half-line could not sustain
the nine-window exclusion there. The same 12/25 therefore holds in the limit. This example
illustrates the general argument. It is not a new period-five record. The Lean corollary
`paired_columns_period_five` gives 13/28 with eight extra columns. The positive addition
above is the graph argument outside Lean.

## Scope

For E3 this supplies a constraint on an entire region of an evolution, including a region
of the single seed. A proof of balance would need much more. Even the 13/28 floor allows a
fixed white advantage. A bound on one column does not follow from this area inequality,
and no frequency estimate for the single seed's nine-windows has been assumed or established.

Run `python3 price.py` for the independent check. See [the Lean replay](LEAN.md) for the
precise boundary, theorem names and build instructions.
