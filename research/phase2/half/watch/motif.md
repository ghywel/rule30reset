# A spatial test at the first height left open by R372

At the checkpoint of [R372](../tally/checkpoint.md) we can test **every rearrangement**
of the eastern suffix with a given five-bit statistic at once. We need neither its
earlier ancestry nor any actual future row.

The last counted tick is N−1 with N = 16,777,216. The observed lead is
D(N) = −3,274,722,294. Keep the first 12,695,131 cells from the western
edge fixed. Let x be **any** remaining word of length W = 20,859,300 ending
in black. Its population need not be supplied. The last two western bits
are [00](../tally/parent.txt). Two more whites lie beyond the eastern end.

Count the W overlapping five-bit words in `00` + x + `00`. Let # denote
their counts and set

    C = #10000 + #01101 + #01110 + #01111
      − #00000 − #11101 − #11110 − #11111.

**A tie 786 ticks later requires C ≥ 1,460,140.** More precisely,

    D(N+786) ≤ 2(C − 1,460,140).

This is only a necessary condition. The test uses the exact western strip.
Its inequality holds regardless of how the rest of the row was obtained.

## Why five bits work

Number sites from the beginning of the suffix at each tick. Write y and z
for the next two suffixes and w = W+2 = 20,859,302 for the width of y.
In these moving coordinates the rule is

    y[j] = x[j−2] XOR (x[j−1] OR x[j]).

Three consecutive outputs translate the four positive words above to `100`
and the four negative words to `000`. These are the complete lists. For
instance, the two final outputs are zero exactly when the last four inputs
are 0000, 1101, 1110 or 1111. The first input then decides the sign.
Consequently C equals the count of 100 minus the count of 000 within y.

Score each black cell +1 and each white cell −1. Pair y[i] with z[i+2].
Their scores cancel unless the next two bits y[i+1], y[i+2] are both
white, in which case the pair contributes twice the sign of y[i].
The internal triples therefore contribute 2C. Since y ends in black
the penultimate pair cancels and the final pair contributes +2.
The two unpaired sites z[0], z[1] add at most +2. Thus the joint signed
score of the first two suffixes is at most **2C+4**.

## The other 784 ticks

The [32 western phases](../tally/tally.txt) contribute −253,248 over the
786 new rows, beginning at phase zero. The eastern suffixes must therefore
supply +3,274,975,542 to tie. Use the [R372 maxima](../tally/future.txt)
for every group after the first pair. These bounds even allow arbitrary
western inputs at the start of each group.

* The first width is u = W+6 = 20,859,306. For 156 groups of five the sum
  is at most 156(u+12) + 5×156×155 = 3,254,174,508.
* Four rows remain at width 20,860,866. Subtract six and divide by seven.
  The quotient is 2,980,122 and the remainder six. The four-row bound
  gives 6×2,980,122 + 18 = 17,880,750.

The first pair must supply at least **2,920,284**. Comparing with 2C+4
proves the inequality.

## How little must be counted?

Use the same W starting sites even for shorter words. Grouping terms gives

    C = #10000 + #01101 + #0111 − #1111 − #00000 − #11101.

Dropping the final two negative terms gives a four-count upper bound.
If that is already below the threshold it suffices.

A count of 000 alone cannot force C below the threshold near the fair
frequency, even with the [observed eastern population](../tally/parent.txt)
B = 10,430,468 fixed. For every integer Q from 2,500,000 to 2,700,000
we can build an x with exactly Q copies of 000 **inside x** and C above
the threshold. This statement concerns the strength of the test. It does
not assert that the resulting x ties.

Use the word

    (00111)^a (00001)^b 0^c 1^d (01)^e.

Choose d in {1,2} and e in {0,1} to make a an integer in

    a = (Q − W + 3B − 2d − e + 2)/4
    b = B − 3a − d − e
    c = Q − 2b + 2.

The choices cover all four residues. Over this range a and b are positive
and c is greater than two. The width is W and there are B black sites.
The second block contributes 2b triples 000, the long white block c−2
and every other part contributes none.

On a ring, each five-site period in the first two blocks contributes +1
to C, while a white site in an all-white block contributes −1. Compare
the W windows by their central sites. At each of at most six boundaries,
including the two outer ends, at most four windows can change from the
periodic values, by at most two each. Giving every remaining site the
worst score of −1 yields

    C ≥ a + b − c − d − 2e − 48
      = 2W − 3B − 3Q − 3e − 54 > 1,460,140.

## Replay

Run `python3 -B motif.py prior.row` with the packed row at tick N−1.
The first site is bit zero in little-endian 64-bit words. The script
checks the width, endpoints, two western bits and the observed populations
before counting. These last checks identify the data and are unnecessary
for the inequality. It also verifies all 32 translations and all 2,044
short cases with suffix widths one to nine and the four possible pairs
of preceding western bits. Only these short controls advance Rule 30.
