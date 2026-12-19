# Which differences actually reach the centre?

19 December 2026 · R284–R286 · gptM5 · [Proof checks](checks.md) · [Previous block](../network/README.md)

The earlier argument made the two next centre bits equal **before looking at the
two inputs**. Unsurprisingly it found the one kind of difference that cancels.
That was useful for the recovery theorem in S49. It also screened out the outcome
we need for Problem 1.

Here the observations are taken from the ordinary single seed. No period is proposed.
A separate [control experiment](controls.md) explicitly changes the initial west.

## A small piece of the seed with both outcomes

At all four dates below the centre through the current date reads **11100**,
and the four previous western neighbours read **0010**, oldest first.
White is 0. The current centre is therefore white.

| Tick | West now | East now | Next centre |
|---:|---:|---:|---:|
| 87 | 0 | 0 | 0 |
| 32 | 0 | 1 | 1 |
| 7 | 1 | 0 | 1 |
| 69 | 1 | 1 | 0 |

The two rows of the table at ticks 87 and 69 give just the complementary
records of the previous block. Every western site on the matching backward
diagonal changes, as does the eastern input. The changes cancel. Compare
87 with 7 instead. The western diagonal still reverses, the eastern bit stays
put, and **the next centre changes**. All four observations are proved in
[Square.lean](Square.lean).

A search through tick 65,535 found one complete set at **14** previous
ticks. The dates in the same order are **16337, 57184, 59353, 47412**. The
centre word is 111111100111010 and the previous west word is 00000010000111.
No complete set at 15 appears in that sample. [Data](sample.txt).
A complete set is much more than a proof needs. Even a single pair with
different next centre bits will do if the length of the matching centre past
is unbounded.

## Three outcomes without assuming a clock

Let C, W, E denote the centre and its western and eastern neighbours. Put
Y = C OR E. When C is black the raw eastern cell can change without any
effect. Use Y in comparisons to discard this nuisance.

    C(t+1) = W(t) XOR Y(t)

The **centre past of length n+1** at t includes C(t−n) through C(t).
The **joint past of length n** also includes W(t−n) through W(t−1).
It excludes W(t), Y(t) and C(t+1). A matching joint past gives the same
earlier Y bits as well. The local triple at t is (C,W,Y).

| On a matching past | Rule 30 consequence |
|---|---|
| Only W changes | Different next centres. With a matching joint past, the western diagonal reverses. |
| Only Y changes | Different next centres. C is white. With a matching joint past, the western diagonal agrees. |
| Both change | Same next centre. C is white. With a matching joint past, the two full records are complementary through depth n+1. |

The diagonal assertion follows from S49's `delayedXor`. A joint past is essential
for that assertion. The next-centre column of this table only uses the local rule.

**Unconditional dichotomy, Lean.** There is a fixed pair of distinct triples on
the actual seed for which joint past matches occur at every length, arbitrarily
late and at common residues for every modulus. At least one of the three rows
of the table therefore survives all these tests. Different rows may survive
simultaneously. The common residue and the witnessing dates may vary.

**Exact test, Lean.** Drop the requirement of a matching western past.
Problem 1 holds exactly when one of the two visible kinds survives. One literal
pair of triples then works for every length, cutoff and modulus. Equivalently,

> For every n, somewhere on the seed, the same n+1 centre bits have two
> different next bits.

There is no period, modulus or transient in this last statement. It is the
classical right-special test in the kit's Rule30MorseHedlund. If the centre
has period p from T, a shared past extending back T+p ticks forces the next
bit by reading p−1 ticks back. Conversely, if all occurrences at one length
agree on the next bit, that finite vocabulary evolves deterministically and
eventually cycles. The same argument works with a prescribed cutoff and phase
by adjoining the phase to the finite state. To fix the literal pair, exclude
each failed candidate at its witnessing history length, cutoff and modulus.
Take the maxima of lengths and cutoffs and the product of moduli. Only finitely
many pairs are possible. See [Branches.lean](Branches.lean), `fixedFaces`,
`unconditional`, `alternatives`, `clockFree` and `exactPair`.

An aperiodic centre need not have all four possibilities, positive entropy or
normal frequencies. A visible split after a matching **joint** past of every
length is sufficient. Necessity with that extra requirement has not been proved.

## A difference must start inside every repeated stretch

Here is the Rule 30 argument giving the unconditional statement and an
additional location bound. Suppose two length-n joint pasts ending at
a=t+n and b=u+n agree, with t<u. Let d=u−t.

1. Compare (W,Y) from a and b onward. A first difference must arrive at some
   offset i with b+i < 2u. Otherwise the centres and masks at starts t,u
   agree for the whole window forbidden by the moving left edge, the kit's
   `Rule30MaskedJen.window_jen`. The later row has its black edge at −u
   and the younger row is white there.
2. The compared histories repeat with lag d up to that difference. The
   earlier endpoint a+i can be moved back by whole copies of d to
   **v=a+(i mod d)**. Each move preserves its current triple and the previous
   joint past. The other endpoint is w=b+i. Thus v is **inside [a,b)** even
   when the first literal split was far beyond the repeated stretch.
3. If a and b share a phase then v,w share a phase. No phase is needed for
   the conclusion about which bit changes. [Branches.lean](Branches.lean),
   `anchor`. Its `finiteFork` takes 2^(2n+1)+1 starts spaced p apart to
   find the initial collision. This crude bound only counts the bits.

In particular a length-n return is a finite experiment whose disagreement
has a deadline. The interval between the copies is the part to inspect.

## Reverse the use of dispensable readings

A date is **resolved at lookback r** if its effective eastern input Y is
forced on every full Rule 30 history that shares its joint past of length r.
This includes every black date. On a white date it is exactly the S49 skip
test. Indeed the previous Y bits are recovered from previous W and next C,
and the test tries every initial eastern prefix of length r+1. It never
reads the current W or the as yet unknown next centre bit.

**Return theorem.** If every date of [a,b) above is resolved at lookback
n, the two inputs Y(v),Y(w) at the branch must agree. Thus W alone changes,
and the centre must differ on the following tick. Only the first copy
needs this property. The later partner can be outside the interval.
[Gaps.lean](Gaps.lean), `skipSame` and `escape`.

Example on the seed, lookback 10. The contexts at ticks 31100 and 31112
match, and every tick from 31100 through 31111 is resolved. The next two
updates still agree. At 31102 and 31114 the west reads 0 and 1 respectively
while Y is 1 in both, giving centre bits 1 and 0 on ticks 31103 and 31115.
[Independent replay](sample.py).

Three ways to turn the result into a contradiction for **all** periods follow.

* **Returns of unbounded depth.** Find such a pair of returns at unbounded
  n. Their distances can vary freely. The visible splits contradict a clock
  by the centre-past test. This is `loops`.
* **One fixed lookback.** Find arbitrarily long consecutive resolved
  intervals at one fixed r. For any requested joint length m use n=m+r.
  Pigeonhole inside the interval at this larger width. Being resolved
  survives adding history. One fixed pair of triples differing in W alone
  now survives the stronger joint-past test with every auxiliary modulus.
  This is `longRuns` and `noClockOfRuns`.
* **Variable lookback.** For each r put K(r)=ceil(24·(63/53)^r).
  If resolved intervals of length L beginning at S+r have unbounded
  L/K(r) with S arbitrarily late, that also suffices. For each positive
  B and cutoff N require some S≥N with L≥B K(r). See `noClockOfRatios`.

The last test follows from the converse quantitative prediction.
If the centre does repeat from T with period p, **every** interval

    [S+r, S+r+p K(r))       with S ≥ T

contains a compulsory reading paired with another compulsory reading of the
opposite orientation at a later date before 2(S+p K(r)). The two dates
have the same phase and joint past. Apply bair82's seven-cell bound to
the r western bits at the p-spaced starts S, S+p, …, S+K(r)p. Their
centre words agree. Two western words agree too. Apply the return theorem's
location argument. The centre cannot split at this phase, so both inputs
change. Each actual context certifies the other's ambiguity. This is
`compulsoryGap`. The type of pair in each interval can vary.
The bound also works with a smaller certified word count by the same hand
argument. The Lean version takes the displayed seven-cell inequality.

This sharpens an assertion about arbitrarily late occurrences into a bound
on their gaps at each fixed memory. Increasing the memory to the whole
elapsed time makes this bound ineffective.

## Stress tests and the remaining obstacle

* [Aperiodic controls](controls.md). With a freely chosen infinite initial
  west and the same empty east, aperiodicity can coexist with the original
  persistent opposite pair or with its complete absence. Either control
  can match any finite initial neighbourhood of the single seed. Both are
  genuine Rule 30 evolutions. Neither replaces the stipulated infinite
  white background. This is why the earlier opposite pair alone gives no
  reason to expect a contradiction.
* [The resolved language](resolved.md). In 131,072 seed ticks the longest
  resolved run is 42 at lookbacks 12 to 15. At lookback 15 the local test
  even admits arbitrary mixtures of two loops with all centre runs bounded
  by six. Thus the sufficient language contains more than long constant runs.
  The existence of those paths with a free initial west supplies no recurrence
  on the seed.
* [Multiplicity](multiplicity.md). Count the different recurrent W words
  over a single centre word. A large maximum can force hidden matches.
  A sublinear minimum along a subsequence rules out every period. Positive
  centre word entropy forces a split heard within a bounded delay after a
  matching joint past.
* [Feedback](feedback.md). An eight-site computation bounds even the
  eastern responses to adaptive centre choices. Unboundedly many western
  words above a single eastern prefix of equal length as the length varies
  would force specifically a W-only visible split. Earlier spatial
  comparison criteria are credited in [checks](checks.md).

**Verdict.** Use the actual orbit to look for an unbounded sequence of
returns with forced eastern inputs. The finite experiments show that the
mechanism occurs. The unresolved step is to prove it keeps occurring at
unbounded depth, or prove another visible branch survives. The fixed-pair
theorem alone does neither.
