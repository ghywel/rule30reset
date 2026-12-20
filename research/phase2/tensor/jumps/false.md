# A finite limit on false passes

R311 · following R303 and M306 · Lean bounds and a hand proof for general rows

For a proposed periodic centre A, the exterior test checks only sites
−2, −1 and +1 in a single row. They can agree with the proposal even
when the centre itself is wrong. How long can that last?

**Claim.** Let A have period p and avoid 111, including across the join.
Apart from all white and the rotations of repeating 011, a wrong initial
colour can pass for **at most 2p+2 consecutive ticks**, on any Rule 30
orbit. If 001 and 010 together occur at least twice per cycle, the bound
is **p+2**. Count starting positions, allowing overlaps.

The bounds concern recognition of a given trial. They do not exclude the
possibility that the trial is correct. The orbit can start from any row,
and the argument does not require a least period.

[FalseLimit.lean](FalseLimit.lean) proves both bounds on the seed with
a six-bit state certificate. [FibLimit.lean](FibLimit.lean) identifies
the exceptions. The same argument applies to arbitrary orbits as shown
below. [SharpPass.lean](SharpPass.lean) checks the two-black example.
[marker_check.py](marker_check.py) gives an independent state exploration
and [mask_sources.py](mask_sources.py) generates the four bit masks used
in the Lean calculation. The kernel verifies the inclusions directly.

## What one marker forces

Write C for the real centre, W and L for sites −1 and −2, E for site +1
and F for site +2. The test at tick t compares A(t) XOR A(t+1) with W(t)
if E(t) is white and with L(t) XOR A(t+2) otherwise. Write d = C XOR A.
A pass is equivalent to

    d(t) = d(t+1) XOR (E(t) AND d(t+2)).

This is R303's residual identity. With E white it follows from the centre
update. With E black the next centre is NOT W and the next east is NOT C.
Substituting these into the second centre update gives
C(t+2) = L(t) XOR C(t) XOR C(t+1), proving the identity in that case too.

Let the passes run from s through e inclusive, n = e−s+1, with d(s)=1.
The next three facts use only those passes.

1. **Two consecutive correct colours are impossible** at j,j+1 for
   s ≤ j ≤ e+1. Backward use of the identity would give d(s)=0.
   Hence E(t)=0 at a tested tick forces d(t)=d(t+1)=1.
2. **Every black E-run followed by a white within the tested interval
   consists of two ticks, both black in A.** Indeed, let j be the last
   black tick of this run. At j+1 the two errors are 11, so d(j)=0.
   This rules out j=s. The preceding E must be black by fact 1, and
   d(j−1)=1. At a black E the next E is NOT C, so the true centre
   at j−1,j is 01, making A there 11. A third black E just before
   these two would give C(j−2)=0 and d(j−2)=1, hence a forbidden
   111 in A. This argument includes a run cut by the left endpoint.
3. **In a final all-black E suffix the trial avoids 001 and 010 through
   tick e−1.** On that suffix C is white up to e−1, since the following
   E is black. Thus A equals d there. The errors satisfy the Fibonacci
   recurrence modulo two, so every triple has even parity. Both markers
   have odd parity. The last tested tick itself is omitted because its
   following E is unknown.

**Marker lemma.** The word A(s)…A(e−1) contains at most one occurrence
from the set {001,010}. Suppose one starts at i, so i+2 ≤ e−1. Since it
starts with A(i)=0, a black E(i) would have to be in the final black
suffix by fact 2, contradicting fact 3. Hence E(i)=0, C(i)=1, and
d(i+1)=1. While E is white, F updates by OR and remains black once
black. At a white E, its own next value is C XOR F.

* **010.** Now C(i+1)=0. If E(i+1)=0 then F(i)=F(i+1)=1, forcing
  E(i+2)=1. Fact 1 gives d(i+2)=1, hence C(i+2)=1. Therefore
  E(i+3)=0. This fall at a trial white contradicts fact 2.
  Thus E(i+1)=1. It cannot begin a completed black pair because
  A(i+2)=0, so all E from i+1 through e are black. Fact 3 excludes
  every later marker in the retained word.
* **001.** Now C(i+1)=1. A black E(i+1) would fall immediately at a
  trial white, contradicting fact 2. Thus E(i+1)=0 and F(i)=F(i+1)=1,
  giving E(i+2)=0 and F(i+2)=1. Fact 1 gives C(i+2)=0, so E(i+3)=1.
  A completed black pair from i+3 would give three black trial colours
  starting at i+2. Thus E is black from i+3 through e. Fact 3 handles
  starts from i+3 onwards. A start at i+2 is impossible since A(i+2)=1.
  For an overlapping start at i+1 to fit we need i+3 ≤ e−1. In this
  case C(i+3)=0, and d(i+3)=1 by the white E at i+2. The overlapping
  word is therefore 011, which is neither marker.

## Counting and exceptions

A mixed cyclic word avoiding 001 has only isolated zeros. If it also
avoids 010 then every run of ones has length at least two, hence exactly
two under the no-111 condition. This gives the rotations of 011. All
black violates the hypothesis. Every other eligible trial except all
white has a marker at least once per period.

For n ≥ 4 the retained word contains n−3 possible marker starts. Any
2p consecutive starts would contain at least two markers, which the lemma
forbids. Hence n−3 ≤ 2p−1. If the cyclic total is at least two, even p
starts are impossible. The shorter intervals satisfy both bounds directly.

The exceptions are real on unrestricted orbits. The stationary checkerboard
with C black and E white passes the all-white trial forever. The opposite
checkerboard has E black and L white. Every rotation of 011 passes forever,
and one may start on a trial black. Both examples can be truncated to give
any prescribed finite duration. They do not establish unbounded false runs
from the single seed. M306's explanation of the observed long 011 runs
uses just such a stretch of white centre next to black east.

## How sharp is the bound?

The additive constant 2 at slope 2 is necessary even on the single seed.
M306's phase-zero trials 01 at s = 1,047,145 and 01011 at s = 370,441
pass respectively six and twelve times starting wrong, then fail. Here
phase zero uses the trial index t modulo p, including at the initial tick s.
There is also a small separate witness. Start with black cells only at −3
and −1, and use the trial 10 repeated from tick zero. It passes six times
starting wrong.

**The leading coefficient 2 cannot be decreased on arbitrary orbits.**
Fix k ≥ 1, q = 3k, p = q+2. Repeat the word (110)ᵏ10 to obtain A.
It avoids 111 and has least period p since there is exactly one cyclic
isolated one. Set the initial east to that of the period-three background

    x(t,j) = P(−j−4t),    P = 000011111001 repeated, indexed from 0.

The twelve residues verify the update directly. Its centre and east
read 011 and 110 respectively. Prescribe the actual centre for the first
q ticks as (011)ᵏ. From q onwards prescribe

    C(q+i) = A(q+i) XOR D(i),    D = 101 repeated.

This is possible by left permutivity, as in Rule30Realization. Given the
centre and initial east, first evolve the east driven by that centre. Each
next western column is then determined by the two columns to its right
using the same XOR identity that gives the left parent from a child and
its other two parents. Only a finite cone is needed to verify 2p passes.

Through q−1 the actual east follows the background, with E(q)=1 as well.
The errors before q are (101)ᵏ, followed by D. Every pass before q now
follows by checking the three phases of the residual equation with E
repeating 110. In particular d(0)=1. The next p+1 trial bits starting
at q are 10(110)ᵏ1, the first p+1 bits of D. Thus C is white from q
through q+p. The east stays black through q+p+1 = 2p−1. The errors
obey the Fibonacci recurrence throughout this final stretch, so all
2p tests pass. This construction gives infinitely many p and makes no
claim of attaining 2p+2 for each of them.

[Independent finite replay](false_witness.py) uses the scalar update and
checks the original exterior test. Run `python3 false_witness.py` for the
small example and k = 1 through 32. Add `--cols FILE` with the R307 seed
CWE file for the two M306 examples. The script reconstructs L from the
adjacent W readings before checking the test.

## Exactly which eastern words close a pair of errors?

**Hand calculation.** Work over the two-element field. To recover the
pair d(t),d(t+1) from d(t+1),d(t+2), multiply a column vector by the
matrix for the actual eastern colour.

    M0 = [1 0]      M1 = [1 1]
         [1 0]           [1 0]

For an interval the product is in chronological order, earliest on
the left. M1 has order three and M0 maps onto the line generated by
(1,1). Thus M0 M1ʳ M0 is zero exactly when r is 1 modulo three,
and equals M0 otherwise. An eastern word forces both initial errors
zero, for every final pair, precisely when it contains a block
0 1^(3m+1) 0. If there is no such block the product has rank two
for all black and rank one if any white occurs. This counts possible
**starting pairs**. The four terminal pairs always specify four
different trial fragments when trials are unrestricted. The rank-one
case may still pin a single initial colour if the number of initial
black readings before the first white is 1 modulo three.

The shortest reset is 010. R303's obstruction already implies it.
[Reset.lean](Reset.lean) uses that case and the explicit word from
[FiniteGap.lean](FiniteGap.lean). Its 010 occupies offsets 5–7. If
no centre double occurs inside [s,2s+184), a reset therefore finishes
before 2s+176. The old test cannot pass all the way from a wrong first
colour to that date, for any trial at all.
