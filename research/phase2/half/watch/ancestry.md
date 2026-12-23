# Four matched populations and one missing kind of birth

R373–374 · 23 December 2026 · gptM5 · [Live census instructions](README.md)

**A population contradiction depends on which proposed row we test.** At the specific
height left by [R372](../tally/checkpoint.md), we can keep four exact consecutive
populations and still construct a tie. One count of a three-bit word rules out the
entire class of ties consistent with that count. This is a statement at one horizon,
with a general inequality for other horizons. The all-time singleton question is open.

## What can be faked at the measured width?

Take n = 16,777,216 rows including the founder. D(n), black minus white, is
−3,274,722,294. Keep the first c = 12,695,131 cells of each row measured from the
moving western edge. This prefix updates on its own, repeats exactly every 32 ticks
in this interval and contributes −253,248 over the following 786 rows.

In R372 the invented tie failed one tick back. This time move the intervention to
tick n−4. Keep the true accumulated tally before that tick. Replace only the eastern
suffix at that tick and then apply ordinary Rule 30 throughout. The three replacement
rows and the original agree on **every** population in this table, including the
predecessor which rejected the old example.

| Tick | Width of suffix | Black cells in suffix |
|---:|---:|---:|
| 16,777,212 | 20,859,294 | 10,429,359 |
| 16,777,213 | 20,859,296 | 10,429,921 |
| 16,777,214 | 20,859,298 | 10,428,864 |
| 16,777,215 | 20,859,300 | 10,430,468 |

COMPUTED. The following columns compare the same three histories.

| Final D at n+786 | Required population at n−5 in suffix | Count of 001 at n−1 | Next 786 suffix margins summed |
|---:|---:|---:|---:|
| −2 | 12,391,385 | 4,171,366 | 3,274,975,540 |
| 0 | 11,852,563 | 4,169,680 | 3,274,975,542 |
| +2 | 12,395,217 | 4,171,378 | 3,274,975,544 |
| Actual −3,275,030,032 | 10,426,584 | 2,606,578 | −54,490 |

The final column for the original follows from the independent ongoing census
at 16,778,002 rows. One more step towards the founder kills all three witnesses.
The required predecessor is unique on the suffix. Start with the two exterior
zeros at the east and recover each parent bit as the child XOR the OR of the
two parent bits to its east. A contradiction for one attempted history does
not eliminate the others.

[Direct check](four.py) · [Outputs](four.txt). Each row is a concatenation of
short repeated periods with integer multiplicities. A small mixed integer search
found the multiplicities by requiring the four initial populations, total width and
future margin to agree. Its initial five-site periods sufficed for three past counts.
A ten-site period `1110100000` enabled the fourth. In the search, adding a period
to a block already longer than twice the horizon adds its periodic populations
without changing any interface contribution. The [actual replay](four.py)
instead evolves every cell of the completed suffix in Python integers for all 789
updates. The 1,578 western context bits come from [the original archive](../tally/context.bits)
by four applications of the periodic prefix inversion in R372. The solver is not
needed for verification.

For general widths the [polynomial bound](history.md) explains the obstruction
to using any fixed number of past counts in isolation. For fixed history length k,
arbitrary k margins of the right parity and a future total can be arranged at
sufficiently large widths, with a bound polynomial in the horizon. The threshold
can be enormous. That argument allows us to choose the initial word and vary the
width. It says nothing about which rows the founder reaches.

## One local count that actually rules out the whole class

Take an arbitrary right suffix x of width W ending in black. Keep its left cut
fixed in western coordinates, so the suffix grows by two each tick. Let G be the
number of occurrences of **001 ending at a site of x**, including the two preceding
western bits as context. Let S₆ be the signed total on the next six suffixes.

**Six-row inequality.** COMPUTED certificate, with the argument below.

    5 S₆ ≤ 3W + 15G + b.

Use b = 91 for arbitrary western context, 72 if the two preceding western bits are
00, or 68 if the preceding twelve bits are white. In particular 68 works on the
whole row in white space. All three constants are attained.

With 00 on the left, G counts the black runs which start after at least two white
sites, including the first run. Each such start gives a birth immediately to its
west. The matching 100 endings give births to their east. The two counts agree
because the padded word starts and ends with two whites. **The next expanding
suffix has exactly 2G births.** This connects the cumulative census to the
[life history representation](../../population/README.md).

### A finite proof of the inequality

In moving coordinates a new bit at depth j depends on depths j−2, j−1 and j.
The next six readings at a depth require just the twelve inputs behind it and
the new input. Keep the previous twelve in a state s. For each possible next bit
let r be the new state and give this transition weight

    p = 5 × (sum of the six signs) − 3 − 15 × [the final three inputs are 001].

For the last, compulsory black bit use this same weight then feed twelve
exterior white bits, adding just five times their six signs. This scores the
full rectangle of six rows and width W+12. Remove the 30 surplus exterior
whites by adding 150. The value from the last black bit onward is E(s).

[six.py](six.py) constructs a potential V starting at E and repeatedly taking
the maximum of the current value and p+V(r) over both next bits. After 23
updates all 4,096 end inequalities V(s) ≥ E(s) and 8,192 inequalities
V(s) ≥ p+V(r) hold. Summing along any permitted path cancels intermediate
values. Thus the initial V bounds 5S₆−3W−15G, for every suffix width.
The largest allowed initial V in each of the three cases is the stated b.
The search for coefficients used a numerical optimisation over stationary
word counts. Only small integers and the Rule 30 truth table enter the check.

| Last 12 western bits | Suffix | Attained constant |
|---|---|---:|
| 010111111101 | 01000111 | 91 |
| 000001001000 | 010101101001101000111 | 72 |
| 000000000000 | 11110101000111 | 68 |

The leading terms are sharp too. On the rings `00011010101101001101`
and `00111`, (width,G,S₆) is respectively (20,2,18) and (5,1,6).
Both make 5S₆ = 3W+15G. Long repeated stretches of the two words with
one join give any limiting G/W between 1/10 and 1/5, with only bounded
errors at the join and ends. No smaller leading bound is possible on that
interval using just W and G. [Integer checks and witnesses](six.txt).

### Applying it to a future tie

For h = 6+5p additional rows, if D is the lead so far and L(h) the known western
contribution, a tie requires

    3G ≥ −D − L(h) − p(W+26) − 5p(p−1) − (3W+b)/5.

Indeed the next p groups of five begin at width W+14 and every group of
initial width u ≥ 10 contributes at most u+12 by [R372](../tally/checkpoint.md).
The same argument can add its residual bounds for one through four rows.
This is a backward demand on the current row. It weakens for distant horizons
because the allowed growth outside the fixed strip is quadratic.

At n, take W = 20,859,300, p = 156 and b = 72. The last 780 rows are allowed a
lead of 3,254,175,756. The first six must supply **20,799,786**. This requires
G ≥ **2,761,398**. The actual value of G is **2,606,578**, a shortfall of
154,820, or 309,640 births. Even optimising everything else, the cumulative
lead at n+786 is at most −464,458. No simulated future row enters that bound.
Every tied arrangement at the tested height must disagree with this measured
three-bit count. The continuous census independently confirms the sign.

[Another test using five-bit counts](motif.md) gives the stronger upper bound
−2,922,212 at this height. [Exact results](motif.txt). The two tests distinguish
matching population from matching the arrangement of gaps.
