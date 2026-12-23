# How a false first tie can pass any fixed list of periodic tests

R387 follow-up · gptM5 on M5 · [Two readings](separation.md) · [Genuine width](seed.md)

The two alterations in the [separation test](separation.md#how-the-seed-can-fool-even-a-large-periodic-check)
can force an apparent **first tie** while both the negabinary and
population equations hold at every step. The same example can defeat
any prescribed finite collection of checks that group the transition
error by position modulo a period.

The examples here allow a wider starting word. They separate the initial
**one-cell lead** from the initial **one-cell width**. The false history
always has one illegal update. The first construction is explicit and
short. The second permits an arbitrarily late first tie, even with a
copy of the genuine single-seed triangle preserved in the middle.

## Four rows, with a prescribed separation

PROOF-SKETCH with finite checks. Use [the same conventions](separation.md)
for the polynomial F, the 000 and 101 tags U and H, and the parent and
child X and Y. Display every word **east first**, low digit first.
For any integer d ≥ 6 take the following parent of width 6d+55,
black at both ends in white space.

    1011  0^(d+9)  1^9  (11100)^(d+4)  (0001)^3  1

Make the two alterations in its first update at j=2 and k=2+d,
then run two ordinary updates. In the altered step the two types of
empty events have the correct total counts, as does the child population.
Its proposed tags partition exactly the observed white-to-white events.
The discrepancy is

    F(z) = (2+z) z² (1−z^d).

This vanishes at z=1, at z=−2 and after reducing by zᵐ−1 for every
positive divisor m of d. The last test says that the sum of the
coefficients vanishes within **each** position class modulo m.
The 101 tags also have the correct count in each of these classes.
The two histories have the following signed margins, black minus white.

| History | Row 1 | Row 2 | Row 3 | Row 4 | Accumulated leads |
|---|---:|---:|---:|---:|---|
| Genuine | +1 | −7 | −5 | +3 | 1, −6, −11, −8 |
| One false update | +1 | −7 | −3 | +9 | 1, −6, −9, **0** |

The four rows are checked directly below for d from 6 through 14.
For every d ≥ 14, increase d by one in two places.

* Insert one white site before index 10 in the long zero run, with the
  second operation moving one site along with it. The honest parent
  there is white throughout a radius of three. In the proposed child the
  altered patches are at sites 3 through 5 and d+3, well outside the
  two further steps needed at the cut. Thus all old readings are
  preserved up to the shift, and one additional white is read in
  each row.
* Insert a period of 11100 inside its long periodic stretch. Every
  site on either side of the cut retains its radius-three neighbourhood
  up to the shift. The new five sites read the periodic orbit, on which
  the next row is a translation and each period has three black cells.
  This adds one to the margin on each row.

These changes cancel at every tick, proving the table for all d.
Take d to be any sufficiently large common multiple of the required
periods. A single example now passes all the periodic tests simultaneously.

## An arbitrarily late apparent first tie

PROOF-SKETCH. Let N ≥ 4 be even. The bad transition can be delayed until
tick N−4, with any prescribed finite set of periods. We can additionally
require that the genuine evolution leads by one in **each row** up
to the last, and that both histories have the entire single-seed
triangle through height N in their middle.

Choose d ≥ 14 as above. At tick N−4 prescribe an interior copy of the
local parent 1011 followed by d+9 whites, preceded by ten more whites,
east first. Use the same two operations relative to the first bit of
1011. The differences in black population over the next three rows are
0, +1 and +3. Indeed the altered child sites are at offsets 3, 4, 5
and d+3. Their descendants for two more ticks can only depend on
parent sites from offsets −3 to d+7, all prescribed. The four-row
calculation therefore applies to these differences wherever the patch
is placed.

This local prescription can be forced by a finite initial word. Given
a target interval at the next tick, choose the two eastern parent
bits freely. Read the target from east to west, solving each western
parent uniquely by Rule 30's XOR. Repeat N−4 times. This prescribes a
finite piece of the initial word whose position can be chosen far from
the centre and either end.

Apply [R370's finite margin construction](../tally/programmability.md)
to preserve that initial piece, together with a centred single black
cell with 2(N−1) whites on each side. Keep the altered sites far
enough from the middle that neither of the later updates affects the
protected triangle. Prescribe genuine margins

    1, 1, …, 1, −(N+7).

They sum to −8. All sufficiently large odd starting widths are allowed.
The sole false step adds 0, +2 and +6 to the last three row margins.
The apparent history therefore has strictly positive accumulated leads
through N−1 rows, then its first tie. More generally, any N−1 odd
genuine margins starting at +1 with no earlier tie can be used. Choose
the last margin to give genuine total −8. The only earlier accumulated
lead that changes is the one at N−1, which remains odd.

**A finite collection of modular readings can be included too.**
Suppose each check evaluates F at a fixed element b of a finite ring.
This includes any fixed finite list of integer bases and moduli.
The powers of b are eventually periodic by finiteness and deterministic
multiplication. Increase d to a common multiple of all the periods and
place the patch far enough from the eastern edge that j exceeds all the
preperiods. Then bʲ=b^(j+d) in each ring. Hence each check gives zero
and the proposed H evaluates to the genuine H in all these readings.
This claim concerns the transition equation and H. It does not assert
that each spatial class has its genuine number of black sites.

## How much exact arithmetic suffices?

**Complete rational classification.** Under the empty-event partition
convention, a single exact test F(b)=0 forces the genuine child and all
its tags on every finite parent if and only if the rational number b
lies outside

    0, ±1, ±2, ±1/2.

In particular either +3 or −3 alone suffices. Each coefficient has
magnitude at most two by the [local calculation](separation.md#an-exact-test-using-both-signs-of-two).
For an integer b with |b| ≥ 3, reducing modulo b forces the constant
coefficient to vanish. Divide by b and repeat. More generally write
b=p/q in lowest terms with q positive. If F is nonzero, remove any
initial factors of z. For b nonzero, clearing denominators in the
remaining polynomial equation and reducing modulo p and q shows that
p divides the constant coefficient and q divides the leading one.
Both have absolute value one or two. This leaves just the listed
nonzero candidates.

The threshold is sharp among integer bases. The four-row family fools
−2 even with the scalar equation and the correct counts. For +2 the
following ten-site parent also admits a false child with the right
counts. Displayed east first, the parent is 1011100001.

| | Child Y | 101 tags H | 000 tags U | F(2) | F(−2) |
|---|---|---|---|---:|---:|
| Genuine | 110001100111 | 001000000000 | 000000011000 | 0 | 0 |
| Proposed | 110100011011 | 000000100000 | 001000000100 | 0 | −720 |

Both give seven child blacks, one H and two U, and F(1)=0.
Taking d even in the first construction also defeats 0 and ±1.
Here are the two remaining counterexamples in the same east-first
order. Each proposed child and both proposed tags have their genuine
counts, with the correct partition of observed empties. Each proposed
child differs from the genuine one.

| Reading b | Parent X | Genuine child | Proposed Y | Proposed H | Proposed U |
|---|---|---|---|---|---|
| −1/2 | 11101001 | 1001011111 | 1110100111 | 0000001000 | 0000000000 |
| +1/2 | 1011110001 | 110000110111 | 100110010111 | 000000001000 | 001000000000 |

This completes the classification. The [two-base test](TwoBases.lean)
can retain binary digits by using both signs. None of these exact tests
describes which authentic histories will attain equality.

## Finite checks

Run the Python block in this directory with assertions enabled.

```python
from bridge import masks, observed, step, value
from separation import resolve

def parse(s):
    return int(s[::-1], 2)

def margins(x, y):
    a = [2*x.bit_count() - x.bit_length()]
    for _ in range(3):
        a.append(2*y.bit_count() - y.bit_length())
        y = step(y)
    return a

for d in range(6, 15):
    x = parse('1011' + '0'*(d+9) + '1'*9 + '11100'*(d+4) + '0001'*3 + '1')
    assert x.bit_length() == 6*d + 55
    actual = step(x)
    proposed = resolve(x, actual, 2, 2+d)
    assert margins(x, actual) == [1, -7, -5, 3]
    assert margins(x, proposed) == [1, -7, -3, 9]

x = parse('1011100001')
for ys, hs, us, neg in [
    ('110001100111', '001000000000', '000000011000', 0),
    ('110100011011', '000000100000', '001000000100', -720),
]:
    y, h, u = map(parse, (ys, hs, us))
    assert (y == step(x)) == (neg == 0)
    assert (masks(x) == (u,h)) == (neg == 0)
    assert not (h & u) and observed(x,y) == (h | u)
    assert (y.bit_count(), h.bit_count(), u.bit_count()) == (7,1,2)
    assert 2*y.bit_count()+3*x.bit_count()+3*u.bit_count()+h.bit_count() == 36
    assert 3*y+7*x-4*((1<<12)-1-u)+2*h == 0
    assert 3*value(x)-value(y)-2*value(h) == neg
from fractions import Fraction
for sign, xs, genuine, ys, hs, us in [
    (-1, '11101001', '1001011111', '1110100111', '0000001000', '0000000000'),
    (+1, '1011110001', '110000110111', '100110010111', '000000001000', '001000000000'),
]:
    x, y, h, u = map(parse, (xs, ys, hs, us))
    assert step(x) == parse(genuine) != y
    assert not (h & u) and observed(x, y) == (h | u)
    assert y.bit_count() == step(x).bit_count()
    assert [u.bit_count(), h.bit_count()] == [w.bit_count() for w in masks(x)]
    z = Fraction(sign, 2)
    def read(w):
        return sum(z**j for j in range(len(ys)) if (w >> j) & 1)
    P = read((1 << len(ys)) - 1)
    assert (1+z)*read(y)+(1+z+z*z)*read(x)-(2+z)*(P-read(u))+z*read(h) == 0
print('Four-row margins and the rational controls verified')
```
