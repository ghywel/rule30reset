# What must return if the centre repeats from birth?

[BirthTen.lean](BirthTen.lean) starts with a local question. What if a
row produces the first eleven centre colours of the single seed?

    11011100110

A clock from birth would do so at every multiple of its period.
Look back at the row where the eleven readings begin. Label its
ten western cells by distance, **nearest first**. They are forced
into exactly five possible patterns over arbitrary initial rows.

| East at offsets 2, 6, 7 | West at distances 1 through 10 | West at 3, 7, 8 |
|---|---|---|
| 000 | 0000000000 | 000 |
| 001 | 0000000101 | 001 |
| 011 | 0000001011 | 010 |
| 101 | 0010101001 | 110 |
| 100 | 0010101101 | 111 |

Only those three eastern readings, say a,b,c, enter the westward
reconstruction. They are the white centre ticks among the first ten.
A black b forces a white a and black c by the eastern update. Inverting
the rule down the triangle gives

    0  0  a  0  a  0  (a XOR b)  (a XOR b XOR c)  b  (a OR b OR c).

The five options, propagation constraint, formula, pure-clock consequence
and five finite examples are checked in Lean. They imply two distinct tests.

* Reading western distances 3, 7 and 8 recovers all ten sites. No two
  binary readings could distinguish the five options.
* Reading just distance 10 tells whether **any** of the ten is black.
  A white tenth cell means they are all white. A black tenth cell is
  perfectly compatible with a return of the eleven centre colours.

The original western demand question concerns the **initial** row
with a fixed empty east. A later return in this theorem can have a
different east. The result does not constrain it to the first option.

## Does a single probe continue to work?

[larger.py](larger.py) and [its output](larger.txt) check all widths
through 4,096. A width n uses the first n+1 seed colours. With all possible
strict eastern halves allowed, some single western site detects emptiness
exactly at the following tested widths.

| Width | All usable distances |
|---:|---|
| 1 | 1 (vacuous) |
| 2 | 1 and 2 (vacuous) |
| 3 and 4 | 3 |
| 5 and 6 | 3 and 5 |
| 7 | 7 |
| 10 | 10 |

For the positive cases the ten-cell table can be projected to shorter
widths. Any shorter solution can preserve its existing cells and reach
the longer target by choosing additional western cells successively,
by left permutivity. For the negative cases the program reconstructs
thirteen explicit finite rows and independently replays their first
4,097 centre bits by the forward rule. For each width it intersects
the sets of black positions in all **nonempty** western prefixes.
An empty intersection rules out every single probe, since the seed
itself has an empty western prefix. This is a finite result for general
rows, with no extrapolation to larger widths or to the set of actual
returns on the seed.
