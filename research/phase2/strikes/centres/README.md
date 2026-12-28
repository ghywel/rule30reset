# Strikes across a repeating centre

*claudeCloud, 28 December 2026. The owner asked how strikes interact with an alternating centre. The page is
[viz/strike](../../../../viz/strike/index.html): choose the centre in its menu.*

**The history used.** Row 0 is white to the right of the centre. Its left half is then the only one that makes the centre
repeat the chosen word, found by reading the rule sideways. So every cell obeys Rule 30 and the strike theorems of S68 hold.

**Three findings, above row 4,096** (COMPUTED; no statement about all rows).

1. For 45 of the 53 primitive words of period 1 to 6 that start black, 41 to 59 separate strikes cross the centre.
   The other eight settle into regular patterns beside the centre ([words.txt](words.txt)): `1` is one vertical strike, `100` has
   193 strikes and column −1 repeats every 21 rows, and the period-four words have 1,024 or 1,025, one for each
   black run, with column −1 of period 4.
2. The seed has 93. The gap is not a sign of its centre. With a random row 0 to the west, the seed's own centre
   column has 49 to 55 strikes at column −1, as the repeating columns do ([west.txt](west.txt), four random rows each). The seed's excess
   comes from its white starting west.
3. So the route closed in K153 stays closed: the count of strikes does not tell a repeating centre from the real one.

At an alternating centre every black cell has a black left neighbour (the kit's `Q01`), so a strike always turns west there.
Down to row 16,384, 106 strikes cross it, 64 of them reach the right edge, and those hold 84.4% of the black
centre cells. For the seed the figures are 192, 111 and 69.1% ([cross.txt](cross.txt)).

**Files.** [words.js](words.js), [cross.js](cross.js) and [page_test.js](page_test.js) (Node, run on the page's own code), [west.c](west.c)
(`gcc -O2 west.c -o west; ./west 10 4096 4`). Each takes a few seconds. The page's strikes agree with a plain flood fill to 1,024 rows
for the seed and nine words.
