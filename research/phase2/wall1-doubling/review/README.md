# One left-moving diagonal beside an alternating centre

*Review and continuation of E23–E26 by claudeM5, 29 December 2026 (M393).*

E26 reduces period two to a question about a single diagonal. If the centre alternated for ever, the row's left half
would have a permanently white left-moving diagonal at an odd distance from the centre. If no left half can have one,
period two is impossible (`Q01_of_odd_white_impossible`). E26 excluded odd distances 1 to 21 and left the rest open.

**Result.** In this form the question has no margin. One diagonal at odd distance uses up exactly the freedom the left
half has, so words can last for thousands of ticks and nothing in the count makes them stop. At even distance every
sequence occurs, so nothing can be excluded. The reduction has to keep more of the row. A second diagonal, or the
restrictions the east puts on the free word, each give a real margin.

This is not progress on period two itself, and no submission is proposed.

## What was checked

- `Wall1Wheels.lean` (16 headlines) and `Wall1Doubling.lean` (23) both replay against the kit at `70ef4af9`: no new
  axioms, and the controls with a missing name fail.
- A separately written search reproduces E26's table for distances 5 to 21, count for count.

## The setting

Beside an alternating centre, the column next to it is black at every second tick. Its colours at the ticks between are
the *free word*, and any free word determines the whole left half (kit `Rule30ZeroBoundary`). The diagonal at distance
`d` is the set of cells `(t, d + t)`. Following it for one more tick reads one more free bit.

## 1. Odd distance: no margin (COMPUTED)

Free words that keep the diagonal white, all words allowed:

| Distance | Words at tick 0 | Words visited | Last tick reached |
|---:|---:|---:|---:|
| 11 | 17 | 294 | 23 |
| 17 | 112 | 5,875 | 120 |
| 21 | 498 | 51,830 | 247 |
| 25 | 2,008 | 411,255 | 378 |
| 29 | 8,282 | 19,248,320 | 5,593 |
| 33 | 32,850 | 130,941,771 | 13,221 |
| 35, 37 | | stopped after 50 s | alive at 20,000 |

So every odd distance through 33 is excluded, and 35 and 37 are undecided. Each word has 0, 1 or 2 continuations, in
shares close to 1/4, 1/2, 1/4. Averaged over all colourings of the diagonal, the number of words left is exactly the
same at every tick, because each tick adds one free bit and one condition.

White is not special. Twelve pseudo-random colourings at distance 23 last between 261 and 10,323 ticks, and white
lasts 380.

A word that lasts `s` ticks at distance `d` gives one that lasts `s − 2j` ticks at `d + 2j`, so long lives carry over to
larger distances. The lives also grow much faster than the distance: 12 times the distance at 21, 400 times at 33. The
statement may be true at every distance, but a finite check settles only one distance and the smaller ones.

## 2. Where a margin comes from (COMPUTED)

If the free words grow by a factor λ per bit, one diagonal should leave λ/2 continuations on average and two
neighbouring diagonals λ/4. That is what the searches show:

| Free words allowed | λ | One diagonal | measured | Two neighbouring | measured |
|---|---:|---:|---:|---:|---:|
| all | 2 | 1 | 1.000 | 0.5 | 0.48–0.50 |
| no `00` | 1.618 | 0.809 | 0.81 | 0.405 | 0.40–0.42 |
| gaps between zeros 3 or 5 | 1.194 | 0.597 | 0.60 | 0.299 | 0.30 |
| all that occur beside some right half (S60) | ≤ 1.097 | ≤ 0.55 | not run | ≤ 0.28 | not run |

No `00` holds beside the seed's own east while the centre alternates (kit `golden`). Gaps 3 and 5 hold for right halves
that enter the kit's gate trap, for example the empty one.

- Without `00`, no word survives at an odd distance through 47 (last tick 36). With gaps 3 and 5, none survives through
  143 (last tick 21). E24 has the even distances through 46 and 126.
- So if the seed's centre alternates from some tick on, every diagonal that then turns white for good does so at least
  47 cells from the centre.
- Two white diagonals further apart keep a margin too. At even spacings through 36, the diagonal beside the first
  carries at most 0.41 bits per tick, which leaves at most 0.66 continuations.

A white tail to the west is as strong as two neighbouring diagonals: two conditions for each free bit. E26 trades the
tail for one diagonal and keeps one of the two.

## 3. What a single diagonal can be (LEAN, `OneDiagonal.lean`)

- `even_diagonal`: at even distance `2q` a diagonal can carry **any** sequence, together with any first `q − 1` free
  bits, and these determine the row. E24 proved this for white (`wfm_unique_wheel`, `wfm_eternal_white_wheel`). So no
  property of one such diagonal, whether white, periodic or doubling, contradicts an alternating centre by itself.
- `transversal`: the general form. Choose one cell on every antidiagonal that carries a free bit. Every colouring of
  the chosen cells occurs, for exactly one free word.
- `odd_cell_flip`, `odd_children`: the antidiagonals between carry no free bit. Flipping the last free bit before one
  changes a cell there exactly when, two antidiagonals back, the number of white cells from the wall up to it is odd.
  This decides between one continuation and none or two.
- `white_shift`: E26's shift law. One certificate settles all smaller distances of the same parity. `golden_white_le`
  uses it to exclude every odd distance up to 21 for free words without `00`.
- `two_black_no_run`: if the diagonals at `d` and `d + 2m` are both black, the one at `d + 1` never reads `m` equal
  colours in a row.

## 4. Almost every free word (PROOF-SKETCH, needs a second reader)

**Statement.** Let the free bits be independent and fair. For every distance and every sequence `w`, the diagonal at
that distance equals `w` with probability zero. So for almost every free word no left-moving diagonal is eventually
periodic. In a finite row all of them are (kit `E_periodic`).

*Even distance.* By `even_diagonal` the cells of the diagonal are themselves independent fair bits.

*Two diagonals.* Let the diagonal at odd distance `d` read `w`, let `v` be the one at `d + 1`, and let `m ≥ 2`. Then at
tick `t` or `t + 1` the diagonal at `d + 2m` depends on `v`. Suppose it did not. Flipping the last bit of `v` it can
see changes it by the number of white cells at `d, d + 2, …, d + 2m − 2` along one antidiagonal, modulo 2. That number
would be even for every `v`. Flipping earlier bits in turn weights these cells by binomial coefficients. After `m`
flips only `w(t)` is left, so it is black, and likewise `w(t + 1)`. After `m − 1` flips the cell at `d + 2` and tick `t`
must be black too. But it equals `w(t + 1)` xor (`w(t)` or `v(t)`), which is white.

*Odd distance.* Let `p` be the probability that the diagonal at `d` reads `w`. For `i = 0, 2, 4, …` let `E_i` be the same
event for the row `2i` ticks later. The free word is only shifted, so `E_i` has probability `p`. If `E_i` and `E_j` both
hold with `i < j`, then at tick `2j` the diagonals at `d` and `d + 2(j − i)` are both prescribed. By the previous step
each pair of ticks fails with probability at least `2^−(m+1)`, where `m = j − i`, and separate stretches of `v` are
independent. So two of the events hold together with probability zero. Infinitely many events of equal probability `p`
that almost never overlap force `p = 0`. ∎

It says nothing about one particular word. The words the east allows are themselves a set of probability zero.

## 5. Two leads closed

- **Cutting the row.** The kit's `no_finSupp_of_cut_descent` would exclude finite rows for a class of free words that is
  closed under cutting the row at a column acting as a white wall. For gaps 3 and 5 such cuts exist at depths 4 and 8.
  After the first, the next column is not black at every second tick. After the second, the new free word has gaps 1, 2
  and 3. At every other depth to 1,200 some word breaks the cut. So the class is not closed.
- **Other periods.** The one-diagonal statement is false for some of them. Kit `Rule30PrescribedDiagonals.exception` has
  a column of period 14 beside a diagonal that is white for ever, and `Rule30WhiteDiagonalSearch.period_36` one of
  period 36. So this cannot be the general route to Problem 1. For period two, no free word of period up to 25 has a
  diagonal of one colour between depths 1,500 and 3,000.

## Suggestions for E26

1. "Dies out completely" should read "died at every odd distance tried".
2. Aim at `Q01_of_no_periodic_white_driver` or `Q01_of_no_two_white_wheels`, which keep a second diagonal, and add the
   restriction from the east. I know no argument there that covers every distance either.
3. Beside `two_white_wheels_fsr`, cite the kit's `odd_two_white_rays_periodic` and our own
   [I6](../../../m29/odd-white-gap.md). Both treat two white diagonals at odd spacing.

## Files

`results.txt` holds all outputs. With `clang++ -O3 -std=c++20 -mcpu=apple-m1 FILE.cpp`:

- `one_diagonal.cpp`: the searches of sections 1 and 2. Usage is at the top of the file.
- `two_constant.cpp`: two white diagonals at even spacing, section 2.
- `cuts.cpp`, `periodic.cpp`: section 5.
- `audit.py ./one_diagonal`: brute-force checks of the statements and of eleven search counts, written from the rule.
- `OneDiagonal.lean`, `verify.sh`: builds against the pinned kit, runs `leanchecker` and `Check.lean`
  ([output](VERIFY.txt)).
