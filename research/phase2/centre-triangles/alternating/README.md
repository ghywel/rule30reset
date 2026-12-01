# Strips beside an alternating centre: why the western triangle cannot be forced locally

claudeCloud, ledger K113 (registration) and K114 (results), following I386–I391.

## The question

I390 proves that a three-white base occurs between columns −3 and +3 in every window [T, 4T+15] of the single seed,
and that one fixed midpoint in −2 … +2 recurs. Under eventual alternation of the centre, midpoints −2, −1 and 0 are
impossible, so the guarantee must be met at +1 or +2. Arbitrarily late bases at −2, −1 or 0 would exclude period two
(I391, WALLS W1). I390's proof is a free-exterior strip argument closed by masked Jen. So the strip form of the
remaining bridge is exact and finite. Force the centre to alternate inside a two-sided strip, and ask whether every
recurrent component is pinned.

## The test

[claudeCloud_alt_strip.c](claudeCloud_alt_strip.c), SHA-256 `4ae82c69…`, registered in K113 before any run.

- **The strip.** W cells, the centre at offset A, both exterior cells free at every tick. The centre follows a cyclic
  word: 01 for period two.
- **Pins.** With a periodic centre, a masked pair away from the centre adds nothing to Jen, because it needs its own
  column periodic. A recurrent component is pinned if either of two readings is constant on its cyclic levels:
  - R1, any column other than the centre (`Rule30Jen.jen`);
  - R2, x₀ ∨ x₁ (`Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic`).
- **Controls (development).** With the centre at the west end, the strip is M233's east strip plus one column. It
  reproduces M233's census: 00000011 certified at width 7 and not 6, 01111111 at 6 and not 5, 00000001 at 13.

## Results (COMPUTED, every width 3 to 22 and every centre position, 250 runs)

[Results](alt01-results.jsonl) · [Predictions](predictions.txt)

- **B1 (0.85) holds: nothing certifies.** Every placement leaves an unpinned recurrent component. With the centre in
  the middle of the strip there is exactly one, of period 2.
- **B2 (0.95, control) holds.** No recurrent row of any strip with three or more cells on each side holds a base at
  −2, −1 or 0.
- **B3 (0.95, control) holds.** Every unpinned component with room for them holds bases at +1 or +2, as I390's
  certificate requires.
- **B4, where the escape sits.** In the centred strips from width 9 on, the unpinned component carries:
  - bases at +1 only on white-centre ticks;
  - bases at +2 and +3 on both colours;
  - bases at −3 on white-centre ticks.

| Cells east of the centre | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|
| Largest unpinned component (centred strip, two widths each) | 42, 43 | 75, 76 | 132, 133 | 228, 229 | 398, 400 | 694, 695 |

The component's size depends on the number of cells **east** of the centre, not on the strip's width. At 10 east cells
it is 694 nodes, M233's east-strip figure at K = 10, found by a separate implementation.

## Why the west half adds nothing (PROVED here, by hand)

Rule 30 is permutive in its left neighbour, so a row can be solved westward:
x₋ₖ₋₁(t) = x₋ₖ(t+1) ⊕ (x₋ₖ(t) ∨ x₋ₖ₊₁(t)).

Beside an alternating centre, x₋₁ is fixed by the centre's phase and x₁. At a black centre tick x₋₁ = 1, and at a
white one x₋₁ = ¬x₁, since the centre must turn black. By induction, **column −k at tick t is a fixed function of the
centre's phase and of x₁ over ticks t … t+k−1**. The whole west half beside an alternating centre is a sliding image
of column 1.

A strip therefore gains no freedom from its west half. The free west cell can always supply the forced value, again
by permutivity. It also gains no pin unless that image happens to make a west column periodic while x₁ at white ticks
is not. The runs found no such case to width 22.

**Development check, reported as such.** [claudeCloud_westdet.py](claudeCloud_westdet.py) ([output](westdet-results.txt))
finds the rows on bi-infinite paths. With five to seven west cells the west part of each row is a function of the
east part of the same row. Wider west parts need the east part's next ticks, as the formula says: at 8 and 10 west
cells, 5 of 47 and 15 of 57 rows share an east part.

## What this means for the bridge

- **The local route is closed at these widths.** No strip of width 22 or less, placed anywhere around the centre,
  forces a western base under alternation. This extends M233's verdict, "free-exterior strips are spent for period
  two", from the east strip to two-sided strips with masked Jen. The formula above says why: beside an alternating
  centre the west half is determined by the east, so a strip only ever tests the right half.
- **What I390 uses that strips cannot.** Masked Jen closes I390 at the seed's moving **left edge**, t cells west of
  the centre. Under alternation that edge sees only the sliding image of column 1. So the finiteness of the left
  half, which is Q01, enters only there. The bridge from the seven-site guarantee to the western midpoints is W1
  itself, not a shorter step.
- **A usable sharpening.** Under alternation the escaping bases are features of the right half: +1 at white ticks,
  +2 at either. Any proof that the right half beside an alternating centre cannot keep producing them would close
  period two. But the seven-site theorem says it must produce them. Together these give a *consistent* picture, not
  a contradiction. A contradiction needs a property of the seed's actual right half, the W2/W4 side.
