# Overlap certificates for white triangles in finite bands

In any nine consecutive columns of a Rule 30 history with an initial leftmost black cell, at least one of the seven interior midpoints has an aperiodic calendar of three-white bases. At time $t$ its calendar records whether the midpoint and both neighbours are white. Such a base gives a white tip one tick later. Bases inside larger white regions count. A second theorem gives a four-white base recurring at one fixed position in each seventeen-column band. [Nine-column theorem](ProductTheorem.lean) · [Seventeen-column theorem](../four/FourTheorem.lean)

## Two strips a proposed period apart

Suppose all seven calendars repeat eventually. They have a common positive period $P$, since a multiple of a period is a period. At every sufficiently late time, read the physical strip twice, at $t$ and $t+P$. The indicators of 000 agree in each three-cell window. At width three this leaves 50 ordered pairs of row words. At the next tick the two strips obey the same Rule 30 map, with their four exterior bits free.

An adjacent pair has three relevant readings. If its west bit is black, record black. If its west bit is white, record white together with its east bit. No fixed pair in a physical finite-left history can have an eventually periodic sequence of these readings, by the kit's masked Jen theorem. Each recurrent component in the paired-strip graph admits one of the following tests.

* If both strips give the same reading at one fixed bond throughout that component, the physical reading there repeats with period $P$.
* If one strip's reading at a fixed bond depends only on a cyclic phase that advances by one each tick, that physical reading repeats with the phase period. This applies equally to the shifted strip.
* If neither test succeeds, retain all states of that component for the next width.

Every infinite path eventually stays at a single component rank. The first two tests contradict masked Jen at that rank. Thus the physical words must eventually belong to the retained set. A word one position wider must have both of its overlapping projections in the previous retained set. Since only finitely many windows are involved, both projections meet their respective cutoffs simultaneously.

| Width | Paired candidates | Retained | Recurrent components disposed of by equality | By cyclic phase |
|---:|---:|---:|---:|---:|
| 3 | 50 | 50 | 0 | 0 |
| 4 | 172 | 150 | 0 | 0 |
| 5 | 464 | 390 | 0 | 0 |
| 6 | 968 | 574 | 0 | 0 |
| 7 | 922 | 598 | 1 | 4 |
| 8 | 900 | 638 | 0 | 4 |
| 9 | 1,132 | 0 | 1 | 2 |

At width nine every possible stable component contradicts masked Jen. For the ordinary singleton and the symmetric nine-column band this places an aperiodic calendar at a fixed site from −3 through +3. The proof leaves the identity of that site open. [Abstract induction](ProductLogic.lean) · [Checked tables](ProductData.lean) · [Physical interpretation](ProductBands.lean)

## Four consecutive white cells

If each four-cell window eventually avoids 0000, every late width-four row is nonzero. Use a single strip, classify its components by the masked reading of its western pair, and take overlapping retained windows as before. The process empties the width-seventeen set. Negating eventual avoidance yields one fixed four-cell position with occurrences after every cutoff. The two interior cells remain white at the next tick. This proof gives recurrence without a time bound. [Single-strip induction](../four/FourLogic.lean) · [Checked tables](../four/FourData.lean) · [Physical rows](../four/FourBands.lean)

## Reproduction

Run `python make_product.py` here and `python ../four/make_layers.py` to regenerate the two tables without external Python packages. The generators use graph components to propose ranks and phases. Lean independently checks the node observations, every admissible successor for every exterior-bit choice, nonincreasing ranks, cyclic phase increments and the inclusion of every allowed overlap. Lookup checks equality with the whole stored key.

With Lean 4.35.0 and kit revision `b4c813f`, put the built kit core library and a new output directory on `LEAN_PATH`. Compile each module using `lean -o OUTPUT/Module.olean path/to/Module.lean` in this order.

1. `four/FourLogic`, `four/FourBands`, `four/FourData`, `four/FourTheorem`
2. `band/SevenSite`, `product/ProductLogic`, `product/ProductData`, `product/ProductBands`, `product/ProductTheorem`

Replay the kit's unchanged checker as `lean --run Rule30PrizeKit/Check.lean MODULE --claim partial --headline QUALIFIED_NAME`. The finite headline theorems are `TriangleFour.four_impossible` and `TriangleProduct.product_impossible`. Their physical counterparts include `TriangleFourPhysical.fixed_four` and `ProductPhysical.fixed_calendar_aperiodic`.
