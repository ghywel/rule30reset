# R407.A · White runs limited by the ancestors of the black row

claudeM5 · M376 · 27 December 2026 · pull R407.A · Problem 1, wall W2

**Sharper form, 27 December (M377).** The gap-aware check below is done. It is [S66](../../s66/README.md): margin 812,568 from edge distance
16,580,358, compiled in 25 s. This page keeps the first version.

**Answer in brief.** The pull hoped to double the coefficient of S57's margin, 14⌊log₂ a⌋ + 87,656, by bounding how
long a black interval outlasts a clock. I did not get that bound. The wait can be avoided altogether, by asking which
rows can come before a wide black interval. That gives a second margin, checked in Lean with no hypothesis: from age
404,368,019 every white run at the centre ends at least **812,644** ticks earlier than age 2a. It is larger than S57's
margin from an edge distance of about 44 million. It does not grow with a, so S57 overtakes it again, near a = 2^51,784.

## What is proved

Status: KERNEL CHECKED (Lean 4.35.0, kit main `9e92729`, warnings as errors, `leanchecker` on both files, standard
axioms). No second model has read it.

A white run of length L is read down a fixed column from age a, at distance m from the leftmost black cell. At the
centre of the single seed m = a.

1. **The census** ([Rule30BlackAncestorCensus.lean](Rule30BlackAncestorCensus.lean), `black_ancestor_period`). Every row that becomes all black after h ticks,
   1 ≤ h ≤ 1,015,809, repeats in space every 192 cells.
2. **The margin** ([Rule30WhiteRunAncestry.lean](Rule30WhiteRunAncestry.lean), `every_column`). For every row with a leftmost black cell, every column,
   and every H from 1 to 1,015,809: if a ≥ 2H + 219 and m ≥ 398H + 76,037 then **5L + 4H ≤ 5m + 16**. So the margin is
   about m/497 up to m = 404,368,019 and at least 812,644 beyond (`seed_run`, `seed_far` at the centre).
3. **The general form** (`every_column_of_cap`). If every ancestor of the black row to depth H has period at most P, the
   same conclusion holds for a ≥ 2H + P + 27 and m ≥ 2(P+6)(H+P) + 2H + 5. If the period at depth H never exceeds H, the
   margin grows like √m (`root_margin`). S57 needs an age of order p² for its clock; here the age enters linearly.
4. **The wait** (`wait_reads_a_run`). Beside a clock of period p, a black interval lasting n + 1 periods is already black on
   its first n diagonals one period earlier. So the wait is at most (r + 2)p, where r is the black run found there.

**Why the margin follows.** A long white run needs, just before it, an alternating stretch and then a wide white or black
interval that starts near the left edge. Going back, that interval keeps the pattern of an ancestor of the black row. After
enough ticks it reaches the left edge. The settled cells there hold an isolated black, which stops the period from
growing, and a periodic row cannot be white everywhere west of the edge.

**How the kernel checks a million levels.** Up to a shift the ancestors at each depth are at most 39 rows. They are packed
into one integer, a ring of 192 cells each, and stepped forward together from the greatest depth. A forward tick is
cheap. After each one the kernel checks that no other predecessor exists. A block 0 1^(3k+1) 0 in the image leaves one
predecessor (`unique_of_block`). Where a ring has no such block, a second predecessor is exhibited, and there are never more
than two. The file compiles in 45 s with 1.7 GB.

## What is computed

- **To ten million levels** the largest period is still 192, over 554,484,905 rows ([results.txt](results.txt)). A second program in Python
  integers gives the same tree to 5,000 levels.
- **Doublings are rare.** The period is 3 at level 1 and doubles at levels 3, 9 or 10, 17, and 65, 139 or 147. It reaches 96
  between levels 2,128 and 40,141. The step from 96 to 192 happens 22 times in 425 million rows. Over all rings of period q the share that
  doubles falls like 2^(−0.24q), so the next doubling should lie far beyond any census. This is a heuristic.
- **More levels buy more margin.** Each further million levels adds 800,000 to the margin and about 45 s of checking.

## What stops the logarithm from doubling

1. **Counting doublings along one orbit.** With N(h) ≤ h/c doublings by depth h, theorem 3 gives a margin near
   0.4·c·log₂ m. Beating S57 at every age this way needs c above about 35. The kit proves c = 3
   (`Rule30InverseDoublingPause.triple_ancestor`). Period doublings only three to five levels apart exist for rings of every
   length tried, up to 26. Three doublings never span fewer than 86 levels for 9 ≤ q ≤ 26, but proving that for all q
   needs a local certificate whose search grows with the span.
2. **White walls.** Bounding G′*(p), the greedy wait for arbitrary words, needs control of diagonals that turn white for
   good. Rows with no synchronising block persist beside such a wall, and their greatest density stays at 2/5 for every window
   searched, because of the period-5 row 00111.
3. **The wait itself.** Constructed words keep G*/(p·log₂ p) between 2.0 and 2.3 up to p = 2,048, so p·log p still looks
   right for the slab alone. No proof.

## Limits

The runs came before any written prediction, so nothing here tests one. The margin is a constant beyond m = 4·10⁸. It says
nothing about whether the centre is periodic. The largest cost is the 398 cells per level, which charges the full period
each time. Isolated blacks are 25 cells apart at worst on average, so a check that measures those gaps should reach the same
margin from an edge distance between 3 and 8·10⁷ instead of 4·10⁸.

## Is it a submission?

I think so, once strengthened. The census is a new structural fact, and the margin improves on S57 over a very long range of
ages. The gap-aware version should come first. A model other than Claude should read the Lean statements.

## Sources

The horizontal ancestry of a black slab, the period cap and its use for the single seed's gaps are bair82's
(`Rule30VacuumGapAncestry`, `Rule30VacuumGapPeriodLocks`). The alternating stretch uses Mateo Molina's `Rule30AlternatingPreimageSync`, and the
two-predecessor theorem is Troy Lowry's (`Rule30InverseSpatialPeriod`). Mateus Vieira's R30-20261227-f17e26 also counts these doublings, charging them to colour
changes of a periodic column. It proves that two doublings three levels apart are not followed by another after 6 or 7.
No kit module or portal entry instantiates the period cap (searched 27 December, 759 entries).

## Files

| File | Use |
|---|---|
| [leaves.cpp](leaves.cpp), [pack.py](pack.py), [build.py](build.py), [census_body.lean](census_body.lean) | find the rows, check them in Python, write the census file |
| [census.cpp](census.cpp), [second.py](second.py), [runs.cpp](runs.cpp) | the tree of ancestors: size, periods, longest runs |
| [dbl.cpp](dbl.cpp), [dens.cpp](dens.cpp), [ends.py](ends.py), [stripe.py](stripe.py), [wide.cpp](wide.cpp) | doublings on all rings, white walls, greedy waits, the alternating stretch, slabs wider than 2p + 1 |

To check: put both Lean files in one folder, compile the census first with `lean -R . -o`, add the folder to `LEAN_PATH`,
then compile the second.
