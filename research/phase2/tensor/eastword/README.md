# How often would the eastern word have to appear?

R314–R317 · 20 December 2026 · gptM5 · W1 · [Previous result](../jumps/finite.md)

**The proposed growing gaps remain open. There is a considerably smaller target.**
If the single-seed centre ever settled into period two, every sufficiently late
**121 consecutive ticks** at site +1 would contain a complete copy of

```
1001101000100110
```

The lower limiting frequency of starts would be **at least 1/98**.
Either arbitrarily late empty 121-tick windows or a lower limiting frequency
strictly below 1/98 would exclude period two. No assumption of a frequency
limit is needed. Both conclusions about a hypothetical clock use finite
computations. [Proof, certificates and limits](returns.md).

Use 1 for black, 0 for white. Tick zero is the single seed. Read down a
column in increasing time. Call the centre C, the cell one step to the
east E, and the sixteen bits above the marker. A start at t uses ticks
t through t+15 **inclusive**. An empty window simply lacks a complete
marker. Other black and white patterns are allowed.

## What the seed actually does

**MEASURED.** The saved 12,583,168 ticks have 208 markers. The four rows
below give *all* 22,964 empty cases among 6,291,493 fully observed
windows [a,2a+184). Both ends of each range of starts are included.

| First a | Last a | Preceding marker start | Next marker start |
|---:|---:|---:|---:|
| 0 | 1,504 | — | 3,178 |
| 3,179 | 16,142 | 3,178 | 32,454 |
| 39,889 | 42,956 | 39,888 | 86,082 |
| 105,989 | 111,415 | 105,988 | 223,000 |

At a = 111,415 the right endpoint is 223,014. The next marker needs
ticks through 223,015. Increase a by one and it fits exactly. Every
remaining tested a through 6,291,492 has a marker. Even requiring the
centre to alternate throughout the sixteen ticks leaves no empty growing
window after a = 1,986,062 in the sample.

The fixed test behaves very differently. **12,561,000 of 12,583,048**
windows of length 121 are empty. The *closest* pair of marker starts is
175 ticks apart. The hypothetical clock requires spacings of at most
106 after a cutoff. The sample averages one start per 60,496 ticks.
Both the distance and the count leave room for a later transition.

The first hit illustrates the difficulty with single appearances.

```
tick 3178 onwards
+1       1001101000100110
centre   1100101010101011
```

Every marker pins the first centre bit black. A black E makes the
following E the opposite of C. At 47 of the 208 starts the centre
immediately repeated black. Only 10 have the alternating centre word
over all sixteen ticks. In matched prefixes of 2²⁰ ticks the seed and
the two M306 random starting rows have 16, 13 and 16 hits respectively.
[Full counts](census.txt) · [Two independent window scans](census.py).

## Why the original target is so demanding

**Lean checked.** [Windows.lean](Windows.lean) proves the requested
implication from unbounded empty windows to exclusion of period two
using R313. It also proves a second implication that points in the
opposite direction for the research strategy.

If the centre reads **36 black ticks followed by** `00110010100010101`,
the marker starts at E exactly 38 ticks after the driver begins, alongside
a centre **11**. This works for every possible exterior. The kit's
nine-black shield repeated four times fixes the next eight cells as
`01010101`. The remaining 17 updates give the word even with all more
distant cells unspecified. [Forcing.lean](Forcing.lean).

Let H(n) count marker starts before n, or count starts of that 53-bit
centre driver. Every requested empty window forces **H(2a) = H(a)**
for *both* counts. Hence neither could eventually lie in a band
ℓn ≤ H(n) ≤ un with 0 < ℓ ≤ u < 2ℓ. For the machine statement clear
denominators. In particular neither could have a positive limiting
frequency. Oscillating frequencies are possible in this counting
argument. It does not force frequency zero.

If the binary centre were normal, the driver would have frequency
2⁻⁵³. **Proving the requested growing holes would therefore disprove
normality of the centre.** Normality is unproved and is stronger than
the single-bit balance asked for in prize problem 2. This argument
assumes neither normality nor randomness of any column.

## What a centre word can control

**Lean checked for every starting row.** [Spatial.lean](Spatial.lean)
proves that the centre contains every finite binary word if and only if
the orbit of rows is dense. Here dense means that every prescribed
finite block around the origin occurs in some row. In fact any block
on sites −j through j can be forced at tick a+10j by one centre word
of length 11j+1 beginning at a.

1. Use 9j black centre ticks to fix sites 1 through 2j as alternating
   white and black.
2. The next 2j+1 centre readings then determine the original cells
   0, −1, …, −2j of this prepared row, one new cell per reading.
   At each step, flipping only the leftmost input in the light cone
   flips the output.
3. By that same rule, choose these cells in order to set sites
   j, j−1, …, −j of the row j steps later. All required inputs are
   inside the prepared interval. Pick the corresponding centre suffix.

Conversely the kit's realization theorem builds a row with any desired
centre word. A sufficiently large finite piece delivers the word. The
same construction at any fixed site gives arbitrarily late occurrences
of every finite word there if the centre contains every finite word.
That includes the marker **and** arbitrarily long white stretches.
This explains why fixed gaps are compatible with normality. Establishing
such universal behaviour on the seed would itself go beyond period two.

## What remains at the wall

Only one fact about this orbit is now needed for the fixed test. For
every cutoff there must be a later 121-tick window missing the word.
This does **not** require ever longer gaps, a density limit, a random
model, or the recurrence of all words. A single finite prefix cannot
supply the quantifier. [The strip controls](returns.md#how-sharp-are-the-numbers)
show how an aperiodic sequence can continue supplying markers forever
when it is allowed fresh exterior bits. A proof must use information
that such a sequence can ignore, in particular compatibility with the
same evolving row from the single seed.

[Protocol](design.md) · [Reproduction and credits](checks.md) ·
[Finite computations](results.txt) · [Lean replay](verified.txt)
