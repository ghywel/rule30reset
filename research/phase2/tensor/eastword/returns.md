# Counting returns from site +1

**COMPUTED with a hand proof (PROOF-SKETCH).** The marker correspondence,
recurrence under alternation on the seed and translation of a 53-sample
budget into the 121-tick claim are Lean checked. The finite graph
certificates are checked externally. [Reproduction](checks.md).

## From a pulse to a marker and back

Assume the centre alternates from a black tick T. Sample the cell E at
+1 on the white centre ticks T+2i+1. A black sample is a pulse. A gap
of five means successive pulses five samples, or ten physical ticks,
apart. Write M for the full sixteen-bit word `1001101000100110`.

For t > T, **M starts at t exactly when a gap of five starts at t+3.**
The first two letters force C(t)=1. Reading E at offsets 3,5,7,9,11,13
gives `100001`. Conversely, [R313](../jumps/Seven.lean) fills in the
other ten bits from a gap of five. [Reading.lean](Reading.lean) checks
both directions and the existence of arbitrarily late starts under
single-seed alternation, via R313 and masked Jen. This last input
matters. A general driven right half can stop producing fives entirely.

## Two finite bounds

A white sample is represented by the next w bits of its row, bit zero
being E. Append two arbitrary bits to that row and update twice with
centre 0 and then 1. Retain the first w sites. Every real path is
admitted and a path can use new outside bits at every step.

After the first white sample, a gap five starts precisely when sites
+1,+2,+5 read 1,1,0. The first white sample can be exceptional.
This is the kit's Rule30GatePulseReturn. The checker also verifies it
on all 2¹⁴ initial right prefixes, taking three physical steps
(black, white, black) and ten more to read the six white samples.

Take n consecutive samples and let m count the starts of gaps of five
among them. For every alternating drive with arbitrarily late fives,
**both inequalities hold on every interval sufficiently far along the
same path**, with a single cutoff independent of n.

| Last width | Records checked | Double steps | Inequality |
|---:|---:|---:|---|
| 32 | 474,018 | 1,896,072 | n ≤ 53m + 52 |
| 34 | 688,854 | 2,755,416 | n ≤ 49m + 54 |

[Generator](marker_cert.cpp) · [Independent verifier](check_marker.py).
Each proof starts with the empty prefix and tries both possible extensions
of every prefix retained from the previous width. At each width the record
supplies a nonnegative integer rank and a tag. Along every edge whose
endpoints are candidates, rank cannot increase. At equal rank the two
vertices belong to the same one of three classes.

1. **Absent.** Each vertex fails the five-start test.
2. **Retain.** Its two extensions are examined at the next width.
3. **Bounded.** Each vertex x has an integer v(x) between 0 and B. For an
   equal-rank edge x → y the verifier checks
   v(y)+1 ≤ v(x)+q·1{a five starts at x}, with (q,B) from the table.

Induct on w. If a tail is in the candidates, its rank eventually
stabilizes there. Its class then stays fixed. Absence contradicts
arbitrarily late fives. Retention puts a tail inside the next candidate
set since the projection is the actual shorter row. Nothing is retained
at the terminal width. Hence the path eventually obeys the potential
inequality at every step. Summing cancels all interior potentials and
costs at most B at the ends. This proves exactly the input called
`Budget` in [Windows.lean](Windows.lean). The verifier checks the local
inequalities without trusting the component search. The proofs use
different ranks and potentials.

**Consequences in physical time.** In any sufficiently late interval
of length 2n+15, take the first white centre tick at least three ticks
after the left endpoint and n consecutive white ticks from there.
Every marked sample supplies a complete distinct M in the interval.
The first possible M starts at offset zero or one. The last one
finishes by offset 2n+14 inclusive.

* n = 53 guarantees one marker, giving **121 ticks**.
* n = 49r+6 guarantees at least r markers in **98r+27 ticks**, for
  any positive r. Equivalently r successive spacings have total length
  at most 98r+12 ticks. Apply the second inequality to the open interval
  between the two endpoint samples with r−1 interior marks.
* Taking the lower limit gives at least 1/98 starts per tick. The
  first bound alone gives only 1/106. Neither implies a limiting rate.

## A finite test before any unknown cutoff

Here there is no appeal to eventual component entry. Count from sample
35 of a black-first alternating drive. Among **successive** complete
M starts whose corresponding pulses are in this range, at most **two**
spacings can exceed 106 physical ticks. If both occur, at least three
ordinary spacings separate them.

The kit's nine allowed successive gaps are `22 24 25 33 35 45 52 53 55`.
The kit also excludes `225`. Between consecutive fives, the intervening
digits must therefore form one of the following words.

| Intervening gaps | Distance between five starts in samples |
|---|---:|
| none | 5 |
| 2 | 7 |
| k twos, then 4, k ≥ 1 | 9+2k |
| j threes, j ≥ 1 | 5+3j |

A distance greater than 53 requires a terminal stretch of 23 twos
followed by 4, or 17 threes followed by 5. The occurrence of the latter
5 belongs to the next marker. The two facts below are finite checks on
arbitrary driven right halves.

* [two_returns.py](two_returns.py) rules out two nonoverlapping copies
  of each of those stretches, even allowing a shared boundary pulse.
  Compute possible terminal windows by propagating the pulse word with
  free outside bits, widening as needed. A hypothetical path between the
  end of the first copy and the end of the second would stay entirely in
  the intersection of forward and backward reachability from those ends.
  Lift both extensions of each surviving vertex. At width 23 for threes,
  or 32 for twos, no full second copy fits downstream of a first end.
  The second copy lies entirely in the tested interval. The first copy
  is used only to bound its possible ends.
* [after33.py](after33.py) starts at a white sample with at least one
  previous sample. Reading two threes and then taking the entire forward
  closure at width 20 gives 18,504 vertices. No later 4 or consecutive
  pair of twos can start there. So an exceptionally long two-run must
  come first. [separated.py](separated.py) checks the interval from its
  terminal pulse (the end of the 4) to the first pulse of any subsequent
  run of 17 threes. The suffix is checked separately, outside the
  pruned interval. At least 29 sample steps and at least four five
  starts lie between them, counting the first endpoint only. Distance
  labels for both minima are checked on every internal edge. The four
  starts include the closing marker of the first long spacing and the
  opening marker of the second, so at least three ordinary spacings
  intervene, spanning at least 2(29−5) = 48 ticks.

These are upper bounds on exceptions. Whether both can occur in one
physical history is unresolved. One long interruption could contain
many empty windows. Counting empty windows as separate exceptions would
be wrong. The finite test applies to a finite stretch by continuing the
centre artificially from its first black tick and using only **complete**
observed copies during the stretch. All possible intervening marker
starts then also fit. The extended drive agrees with E until this
stretch ends.

**A seed example.** Four successive starts are 1,901,547, 1,918,173,
1,925,279 and 1,943,557. All are odd. Their sample spacings 8,313,
3,553 and 9,139 are odd and none equals 2 modulo 3. The table gives
a formal explanation of each spacing in isolation by a long run of
twos and a four. Consecutive such explanations are impossible on one
driven right half. Thus the centre cannot alternate continuously across
this example with 72 prior ticks of alternation. This only tests the
displayed dates.

## How sharp are the numbers?

[Finite control and width 32](marker_sharp.py). At a black driving tick
put integer 0x398ff7886 to the right, with +1 the low bit and zeros
beyond. The first 124 ticks have precisely the two starts 2 and 108.
The 120 ticks [3,123) lack a whole copy. This is a finite right half
with a prescribed centre. No recurrence on that row is claimed.

The free width-32 graph has two loops from the same state with start
spacings 106 and 90 physical ticks. All four seams check. Aperiodic
orders with infinitely many long loops defeat any shorter eventual
window using this strip alone. At [width 34](mean_sharp.py) two loops
give spacings [49] and [49,43] in samples. Concatenate A, B, AA, B,
AAA, B, … to obtain an aperiodic sampled gate with limiting mean
spacing 49. An improved density bound would need additional information.
The controls can change the outer two bits freely. Neither a single
infinite physical right half nor the single seed has been shown to
follow those loops.
