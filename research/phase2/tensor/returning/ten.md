# Every ten-step marker fails within two further ticks

**Finite computer-assisted result.** No [M305 predictor](../predictor/README.md)
has length at most ten on the single seed. We need no assumption that all
words recur. The first 9,721,137 centre and west readings suffice. This
result does not exclude a clock of period ten with a long transient.

Write C,W,E for centre, west, east, and Y=C OR E. A k-step marker records
C₀ through Cₖ and W₀ through Wₖ₋₁. It is equivalently the k symbols
(C,Y) followed by the last centre bit. Use 0 for (0,0), 1 for (0,1) and
2 for (1,1). Conversion follows from C(t+1)=W(t) XOR Y(t).

## All exceptions fit on four rows

[direct.cpp](direct.cpp) enumerates every possible 21-bit starting row
on sites −10 through 10. These sites suffice by finite propagation.
There are 19,308 distinct ten-step markers. **All occur on the seed.**
For 19,306 the seed already gives two visits with different C₁₁. The two
remaining markers have the following witnesses, indexed from tick zero.

| Symbols | C₁₀ | Start | Y₁₀ | W₁₀ | C₁₁ | C₁₂ |
|---|---:|---:|---:|---:|---:|---:|
| 0000000000 | 1 | 4297376 | 1 | 1 | 0 | 1 |
| 0000000000 | 1 | 9721124 | 1 | 1 | 0 | 0 |
| 0000000001 | 0 | 2415750 | 1 | 0 | 1 | 0 |
| 0000000001 | 0 | 4126072 | 1 | 0 | 1 | 1 |

Y₁₀ is forced at **every** visit of each marker. In the first case the
centre is black. In the second C₉=0 and E₉=1 give E₁₀=1 by Rule 30.
If the marker were a predictor, C₁₁ would also be fixed at all visits,
hence W₁₀ would be fixed. The displayed 11-step extension would occur
at every visit and inherit recurrence. The two different C₁₂ readings
then contradict prediction. This is why a disagreement only one step
farther out suffices even if the witness visits themselves are early.

Any shorter predictor has a recurrent ten-step extension by the finite
pigeonhole principle. Such an extension inherits the predictor property,
so the same test rules it out. In fact every possible nine-step marker
already has both next centres by 2,415,761 readings. By 4,801,120 readings
every feasible ten-step marker has occurred. Thus in the latter prefix
**every physically possible one-step continuation** of every nine-step
marker occurs, including both W choices for each feasible current Y.

## Two actual witnesses for any future row

This gives a stronger statement than rejecting the markers. For each of
the 19,308 histories choose two seed starts. For any third launch with
that history, even on a different Rule 30 orbit, at least one of the
two comparisons has its first disagreement on C at offset 11 or 12.
The [argument](components.md) uses XOR at the forced mask. It requires
no assumption about the third launch ever recurring.

[pair.cpp](pair.cpp) constructs the catalogue `pairs.tsv` in the output
directory of ten.sh. The first column interleaves C₀ W₀ … C₉ W₉ C₁₀.
The other columns give zero-based ages of the two witnesses and their
first differing centre offset. Its SHA-256 is
`cbcf87280cd4097df773f034765354ca2f057aea2001f9d3fa7b6dafb27200cd`.

The checker then directly evolves all 33,554,432 possible starting
rows on sites −12 through +12. All satisfy the challenge. Only 32 rows
use the two delayed pairs. The launch-row count is a count of possible
inputs. It is not an estimate of how often those rows occur on the seed.

## Search and limits

[cover.cpp](cover.cpp) independently enumerates feasible histories by
driving a finite eastern half with arbitrary centres. It keeps all possible
current Y choices. Whenever both next centres are present a marker is
rejected. For a proposed fixed next centre b, one observation of 1−b
rules it out. So does rejection of all admissible children for b, since
recurrence requires at least one recurrent child. Taking the earlier of
these times, then the later over the two b choices, gives the rejection
cutoff for this test with depth capped at 13. A missing cutoff is −1.
The seen cutoff ends at the last marker bit. The program includes only
starts with the next centre available. [Results](cover.txt).

At 12,582,912 readings, six of the 44,922 feasible eleven-step markers
have yet to appear and 17 candidates survive this test. [Following the branches farther](eleven.md) reduces that number to 15. Finite coverage
does not prove that a particular word returns infinitely often.

## Reproduction

Run `bash ten.sh NEW_OUTPUT_DIRECTORY`. The script checks both methods
and the digest of M304's first 1,048,576 readings. [tile.cpp](tile.cpp)
evolves four worker threads in independent tiles of 2,048 packed 64-bit
words. An additional 256 cells on each side supply the light cone for
each batch of 256 steps. Outside the growing support the initial buffers
remain white until used. After the midpoint, exterior bits discarded at
each batch cannot reach any later reading. The centre sits in the middle
of a tile. Compile with `-DSCALAR` to bypass ARM vector instructions.

The 12,582,912-row ASCII CWE file, one triple per line, has SHA-256
`4b5feec1b531200b2727e9cd662e67771551dbae273e8d06ea31b201300c12d9`.
Its first 9,721,137 rows have digest
`40a5e00e893306d68dcb5030dff9d6363aaf3b1ecac619e97cc551ab44dde3f2`.
