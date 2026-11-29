# All four temporal two-cell words recur in one of every five Rule 30 columns

Pick five consecutive columns on the integer line. If the initial row has a leftmost black cell, one fixed column
in those five reads each of the words `00`, `01`, `10` and `11` arbitrarily late. Each word is read vertically,
on two consecutive ticks at that column. The right half of the initial row may be infinite.

For the singleton, this says that the same column has black restarts of two distinct kinds arbitrarily late.
It can repeat black immediately (`11`), and it can turn white and then repeat white (`100`). To obtain the
latter word, take a late white pair and follow its white run back to its first tick, choosing the pair after
a known late black tick. The positions of these columns relative to the prize column remain undetermined.

## Six short exclusions

Suppose each of the five columns eventually avoids one of the two repeats. Assign it the digit 0 if it avoids
`00` and 1 if it avoids `11`. Choose a time after which all five restrictions hold. Thirty-one assignments
contain one of the constrained words in the table, written from west to east. A question mark is an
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
force a periodic pair. The extra cells can lie outside the chosen band. Each certificate assigns a nonincreasing
integer to the current row. While the integer is constant, the two western readings advance through a fixed
cyclic word. On an infinite path the integer eventually stays constant. Jen's theorem excludes that periodic
pair in a row with a leftmost black cell. The remaining assignment, `01001`, is excluded below. Recurrence of the two changes of
colour then follows by moving between arbitrarily late black and white readings at the chosen column.
[Jen for rows with a leftmost black cell](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean#L183-L198)

## The last assignment and the finite deadline

The assignment `01001` survives the computed test with eight extra evolved cells in all nine distributions
between the two ends. Put twelve evolved cells to its east and the 17-column graph has three recurrent
components, with 14, 8 and 6 rows. Each forces the western pair onto a periodic word, with periods 9, 5 and 5.
The kernel first checks a table on all 2,048 rows of the western 11-cell strip. That check confines the prefix
of a row followed by 18 valid transitions to a list of 108 prefixes. The kernel then checks all 6,912 extensions
of those prefixes to 17 cells, with all four exterior inputs. Each admitted transition from such a row lowers
the rank or stays at one of the three recurring ranks and advances the corresponding pair word.

Leave an 18-tick margin at the end to apply the prefix check. In the remaining interval the rank is at most 53,
so in any 54 admitted steps it must stay equal at least once. At three successive
gaps between four observation windows, a long enough stretch of one periodic rank would match two
adjacent column readings out to the moving black edge. The finite-window version of Jen's argument
rules this out. Each gap would therefore require a strict decrease between recurring ranks, whereas the
certificate supplies only three such ranks. This bounds the duration of the missing-colour assignment.
[Finite-window Jen argument](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean)

For any cutoff $T$, one site among 0 through 4 starts both repeats between $T$ and $8T+953$, inclusive.
To include both changes of colour, bracket the black pair by a white reading before and after it at the
same site. The black-run bound of Pablo Perez Morales supplies those readings. For $T≥1$, one site
among 0 through 4 finishes all four words by $32T+1993$, with each word starting at or after $T$.
These numerical bounds hold at the band beginning at any initial leftmost black cell. For a displaced
band starting at $i$ with initial left edge at $\ell$, the upper endpoint is
`FiveColumnS39.deadline (i − lo) T`. The finite observation may choose different sites at different cutoffs.
[Black-run bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315957ec96a071e047e0a793c3cdb93acd54/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean#L509-L517)

## The prize centre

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
