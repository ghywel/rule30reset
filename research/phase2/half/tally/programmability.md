# Every finite list of row margins can be realised

22 December 2026 · R370 · PROOF-SKETCH for variable starting words

Start Rule 30 on a white line with a finite word of width W, black at both ends.
At each tick the two outer black sites advance one place outwards. Count the
whole interval between them, including its white cells. Write

    B(t) = number of black cells at tick t
    d(t) = 2B(t) − (W + 2t)          black minus white in that row
    D(k) = d(0) + … + d(k−1)         accumulated lead in the first k rows.

**Theorem.** Fix N ≥ 1 and prescribe any N integers of the same parity.
For every sufficiently large W of that parity there is a starting word with
exactly those row margins d(0), …, d(N−1). Parity is necessary since each
row has width W + 2t.

One may also prescribe a finite prefix starting in black, a finite suffix
ending in black and finitely many interior words, in order, with any fixed
minimum separations. One interior word can be centred exactly if its length
has the parity of W. All these prescriptions are fixed before choosing the width.

For instance, take even N and prescribe N−1 rows at +1 followed by a row at
−(N−1). The accumulated lead climbs by one every tick and first ties at N.
The last margin can instead be two higher or lower at the same W. The
[local comparison](controls.md) shows how little the initial word need change
between the three outcomes.

**Scope.** These rows all follow Rule 30. The freedom is in the starting word.
With W = 1 there is only one choice and this theorem makes no prediction about
a tie. The constructed words can be extremely wide.

## 1. Add the population of a ring

Set r = N−1 and L = 4r+2. For a binary word w of length L, run Rule 30 on
the ring obtained by joining its ends. Let v(w) be the vector of its N row
margins, each measured on exactly L sites.

Reserve a stretch ww in the initial word. Inserting another copy of w at its
middle adds **exactly v(w)** to the margins of the finite evolution. For each
old site, follow its position through the insertion, shifting the sites on
the right by L. Its initial radius-r neighbourhood is unchanged because the
cut has at least r sites of the same periodic pattern on each side. The L
new sites see the periodic pattern throughout their radius-r neighbourhoods.
These neighbourhoods determine all N readings. The outer edges are simply
carried along with their respective sides. Further copies work in the same way.

Reserve one such stretch for every binary word of length L, outside all
prescribed patches. Their order is immaterial. The joins may have complicated
effects on the starting margins. We count them once, then keep them unchanged.

## 2. Subtraction is available too

The sum of v(w) over all 2ᴸ labelled ring words is the zero vector. For each
site at time t the output has the form

    leftmost initial bit XOR a function of the other 2t initial bits.

Indeed the local rule is left XOR (middle OR right). In the next update only
the left parent uses the furthest left ancestor, so induction preserves the
formula. Since 2t+1 ≤ L, this ancestor is distinct on the ring. Toggling it
pairs every input producing black at this site with one producing white.
Sum over sites and ticks.

Thus any **integer** combination of ring vectors can be added. If some
coefficients are negative, add the same large integer to all coefficients.
This changes no margin and leaves only nonnegative numbers of insertions.

## 3. Change one new tick at a time

For tick zero compare a ring with one black site to an all-white ring.
The difference in their margins begins with +2.

For each t from 1 to r compare two rings with just two black sites at
separation 2t and 2t−1 respectively. The other way round the ring their
separation is at least 2t+2. That way there can be no interaction by tick t.
In the short direction the two growing intervals are disjoint through tick
t−1. Hence the two rings have identical black counts at every earlier tick.

At tick t count losses relative to two separated copies of the single seed.

* With separation 2t the two inward edges have a single white site between
  them just before the update. The two isolated edge births become one
  `101 → 0` output. The loss is two.
* With separation 2t−1 the two inward edges are adjacent black sites just
  before the update. Each of these sites would receive an edge birth from
  the other copy, accounting for two lost births. At the left site the
  original output is unchanged because the middle input is black. At the
  right site the new black left neighbour changes the original output from
  black to white. This costs a third black cell.

Every other output sees at most one copy. The first ring therefore has
one extra black cell at tick t. Its margin vector minus the second starts
with t zeros followed by +2. Later entries can have either sign.

Choose the original word to have the required width parity, using a spare
site if needed. Compute its margins. At tick t add the corresponding vector
difference multiplied by half the gap between the desired and current
margins. The multiplier is integral and none of the earlier corrections is
disturbed. After N steps apply the nonnegative insertion counts from §2.
This realises all the requested margins in a finite starting word.

## 4. Fix the width and any protected observations

Reserve a long alternating stretch from the outset. Inserting a period
`01` there increases W by two and changes no margin, since the alternating
configuration is fixed. All larger widths of the same parity follow.

For an exactly centred patch reserve one alternating stretch on each side.
For each possible W modulo four, choose the initial lengths on either side
of the patch to have the parity of (W − patch length)/2. The insertions in
§§1–3 all have even length, so both parities survive. Extend each side up to
the desired length with `01` periods. Taking the larger threshold for the
two residue classes proves the width assertion even with a fixed midpoint.

To protect a local spacetime observation simply prescribe its finite initial
neighbourhood. A single central black site with 2h whites on either side
reproduces the singleton's entire central triangle through tick h. Long white
gaps next to the two black endpoints likewise preserve the singleton's edge
histories on any specified finite strips. The rest of the word can still
supply any prescribed finite list of odd margins.

## A reproducible four-row check

Here is an intentionally large example built by the proof with L = 14.
Start with `1`, then the fourteen-bit words in numerical order, each repeated
eight times with the six adjustments below, then `01`. The leftmost site
is the most significant bit. With white padding the next footprint, two
places wider, is computed by the last line of the loop.

```python
extra = {3: 1, 5: -1, 9: -1, 17: 1, 33: 6, 65: -6}
s = '1' + ''.join(format(i, '014b') * (8 + extra.get(i, 0))
                  for i in range(1 << 14)) + '01'
x = int(s, 2)
assert len(s) == 1_835_011
for t, expected in enumerate([1, 1, 1, -3]):
    assert x.bit_length() == len(s) + 2*t
    assert 2*x.bit_count() - x.bit_length() == expected
    x = x ^ ((x << 1) | (x << 2))
```

The four populations are 917,506, 917,507, 917,508 and 917,507.
Their accumulated leads are 1, 2, 3 and 0.

## A limit on population-only arguments

Any finite family of prescribed margin lists of the same length and parity
can be realised at a common width by taking the maximum of their thresholds.
Thus even with W known, no fixed finite history of whole-row counts determines
the next count across all these starts.

In fact no nonzero polynomial in W and the first N row margins can vanish
for every starting word. Fix any odd margin list. The polynomial vanishes
at infinitely many W, so every coefficient in W vanishes at that list.
Repeating the same one-variable argument on the odd integers in each
coordinate makes every coefficient identically zero. The same holds for
the black counts or the accumulated leads by invertible linear changes of
variables with constant offsets. If d(0) is fixed at +1, apply the argument
to the remaining margins after that substitution.

The quantifiers matter. The construction chooses a word **after** fixing a
finite observation period. It gives neither one finite word realising an
arbitrary infinite sequence nor a test for the future of the single founder.
