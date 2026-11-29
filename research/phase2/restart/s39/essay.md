# All four temporal two-cell words recur in one of every six Rule 30 columns

Pick six consecutive columns on the integer line. If the initial row has a leftmost black cell, one fixed column
in those six reads each of the words `00`, `01`, `10` and `11` arbitrarily late. Each word is read vertically,
on two consecutive ticks at that column. The right half of the initial row may be infinite.

For the singleton, this says that the same column has black restarts of two distinct kinds arbitrarily late.
It can repeat black immediately (`11`), and it can turn white and then repeat white (`100`). To obtain the
latter word, take a late white pair and follow its white run back to its first tick, choosing the pair after
a known late black tick. The positions of these columns relative to the prize column remain undetermined.

## Six short exclusions

Suppose each of the six columns eventually avoids one of the two repeats. Assign it the digit 0 if it avoids
`00` and 1 if it avoids `11`. Choose a time after which all six restrictions hold. Every assignment contains
at least one of the six constrained words in the table, written from west to east. A question mark is an
additional cell that evolves normally and may repeat either colour. The two inputs outside each strip can
change freely on every tick.

| Constrained word and any extra cells | Period forced on the two western cells |
|---|---:|
| `101` | 1 |
| `111` | 1 |
| `000?` | 5 |
| `0011` | 3 |
| `1100` | 3 |
| `0010??` | 5 |

These are periods in the sense of a repeating word. For example, the last test says that if four
neighbours avoid white, white, black and white repeats respectively, then two more evolved cells suffice to
force a periodic pair. The extra cells may lie beyond the original six. Each certificate assigns a nonincreasing
integer to the current row. While the integer is constant, the two western readings advance through a fixed
cyclic word. On an infinite path the integer eventually stays constant. Jen's theorem excludes that periodic
pair in a row with a leftmost black cell. This exhausts the 64 assignments. Recurrence of the two changes of
colour then follows by moving between arbitrarily late black and white readings at the chosen column.
[Jen for rows with a leftmost black cell](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean#L183-L198)

## How long to look on the singleton

For any cutoff $T$, one site among 0 through 5 **starts both repeats** in the interval
$[T,2T+30]$. In the calculation each certificate has rank at most five and its equal-rank steps have a single
common rank. In any six steps the rank must stay equal at least once. Taking such a step near each end of an
interval leaves one periodic pair throughout the middle. The finite-window form of Jen's argument reconstructs
cells westward from those readings. A long enough match reaches the singleton's moving black edge at one time
and the white exterior at the other. This bounds the duration of the match. [Finite-window Jen argument](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean)

To see both changes of colour in a bounded interval as well, bracket the black pair by a white reading before
it and a white reading after it at the same site. The kit's bound on the length of a black run supplies these
readings. For $T ≥ 1$, one site among 0 through 5 **finishes all four pairs by $8T+87$**, with each pair starting
at or after $T$. The finite observation may choose different sites for different cutoffs. For any initial row
with a leftmost black cell, the same deadline depends only on $T$ and the displacement of the six-site band
from that cell. In particular these two numerical bounds hold for the band beginning at the initial leftmost
black of any such row. The constants are upper bounds. [Black-run bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean#L509-L517)

## The five-site boundary and the centre

At width five the sole possible missing-colour assignment is `01001`. If this assignment persists, every
one of its five sites must repeat the opposite colour arbitrarily late. Losing that colour too would
yield a second assignment by changing just its digit. Whether `01001` persists on the singleton is open.
It still passes the strip tests with eight extra cells in every distribution between the two ends.

A hypothetical alternating centre illustrates why locating the column matters. The kit's period-two skeleton
implies that sites −3, −2 and +1 would **each** see all four temporal words arbitrarily late. At +1 the stronger
word `00110` would recur. Thus even observing all four words at both flanks leaves the centre question open.
One sufficient eastern test keeps the phase information. If `10` and `11` at +1 both start arbitrarily late
on the **same** tick parity, then the centre cannot eventually alternate. At a black eastern cell its next bit
is the complement of the current centre. [Period-two skeleton](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean)

The count identities of Matthew Ulrey and other contributors describe the individual centre doublets. The
recurrent spatial windows of KDRonald3 and Claude give horizontal black pairs and sets of three-cell words.
The present result concerns the complete temporal two-letter vocabulary of a fixed site in each translated
band. The proof uses the kit's strip dynamics and Jen's theorems, and the finite-window result also uses its
black-run bound. [Two-block counts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30TwoBlockCounts.lean) · [Windows That Always Return](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261115-2d4add)
