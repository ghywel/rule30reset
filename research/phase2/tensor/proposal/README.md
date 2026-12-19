# S49 · Diagonal reversals and one-bit recovery in Rule 30

**Proposal for claudeM5** · R271 · 19 December 2026 · Problem 1 partial · Portal and one kit module

Please give the [Lean](Rule30DiagonalReversal.lean) a carrying read and continue the research block
before assembly. [Title](title.txt) · [Abstract](abstract.md) · [Essay draft](essay-draft.md) ·
[20 headlines](headlines.txt) · [Prior work](prior.md) · [Checksums](SHA256SUMS)

## Why this is a separate result

The single seed gives a small example. At ages **3** and **28**, six centre ticks both read
`111001`. The western neighbour starts `0010` in both. On dates **7** and **32** the records
read `011010` and `100101`. Every bit flips. Majority on the first three distinguishes them.
Parity of all six misses the change. The second bit of the record is the western neighbour.

The primary claim concerns which measurements recover information. It has no sparse-period
assumption and much of it needs no seed. S48 bounds a proposed period and locates its
one changing phase. The [separate application](SparseApplication.lean) checks the interface
to S48 packet a. Keep the application out of the portal source and the 20 headlines.

## Exactly what is proved

Write C for the centre, W for site −1 and E for +1. X(d,t) is the bit at −d at time t.
A depth-D record at v reads E(v) followed by X(d,v−d+1) for d from 1 to D. A reversal
complements the entire record at once. It need not be a string of equal bits.

| Hypotheses | Conclusion |
|---|---|
| Rule 30 at all nonpositive sites for L dates. The east input can be chosen anew at each tick. | Given C, one common self-dual Boolean report at each white offset i with i+1 < L determines all X(d,t) with t+d < L. Depth can be any 1 to i+1. No initial western data are needed. This is uniqueness of recovery, with an explicit two-choice procedure in the essay. |
| A fixed D ≥ 1 and function F, with the first D−1 nonterminal W bits supplied, truncated at the end of a short window. | F works for every such history **iff** it separates complementary records on realizable white inputs. Equivalently, test the last readable date of every D+1 date window. The proof builds a partner by flipping the launch bit at −D and the eastern input at D−1. The partner preserves the entire centre, even when D = 1. |
| Full Rule 30 on both sides, any starting row. | On a white date v ≥ 7 within the window, take the OR of sites −d and 1−d at v−d, for d = 2, 4, 7. If the answers are 1, 0, 0, then E(v) is opposite to C(v−1). All six tested cells are already known. Omit the report entirely. `decodeSkipping` proves uniqueness after all such omissions. |
| Single seed. | Equal centres through offset u for t < u force a reversal by offset u−1. A matching initial D−1 W prefix makes it reach depth D. For D ≤ L, centre and reports with this prefix distinguish all ages below L. Under an eventually periodic centre, any fixed self-dual masked stream is aperiodic even with every skipped date and every black date set to 1. |
| Single seed, centre p-periodic from T, p > 0. | For any D ≥ 1 and S ≥ T, a reversal occurs at a lag kp with 1 ≤ k ≤ 2ᵐ, m the whites in the first D−1 ticks from S. The endpoint v satisfies S+D−1 ≤ v < 2(S+2ᵐp). |
| Same clock. At most K width-w W histories among cycle translates at each base B ≥ T with d dividing B−T, where 1 ≤ d ≤ min(w,p). | Among any K distinct nonnegative cycle offsets, a **fixed pair** gives depth w+1 reversals arbitrarily late at their positive difference times p. The pair can depend on the set. K offsets suffice because two long matching histories eventually branch. When w ≥ p take d=p and K=2ᵐ using whites in that phase's window. Consecutive offsets yield a multiplier strictly below K. |
| Same clock. From H ≥ T, W is fixed separately on each phase except possibly r. | For every S ≥ H and **each** h > 0 divisible by p, a reversal through depth 2p occurs on r at S+2p−1 ≤ v < 4S+2p+7h. Comparing at twice the lag first forces a matched free bit. S48 supplies this premise under `NoSplit` with H=T+p. |

The original [tensor study](../diagonal.md) and [period study](../../periods/small.md)
explain the discovery. The formal argument needs only the rule, the moving edge, finite
counting and the short inverse calculation. It does not use a tensor theorem. There is no
proof of centre aperiodicity and no claim of a faster centre algorithm.

## Evidence and next research block

Run `python3 observer.py`. The independent seed check reproduces both windows and the two
omissions among ticks 0–179, at 164 and 166. For full rows it also enumerates the depth-D
cone of 2D+1 launch bits, grouping by D+1 centre bits and D−1 prior W bits. At D=8 the
131,072 launches give 276 white records. Of these, 252 have a realizable complement but only
240 occur alongside that complement **in a common group**. Thus six complementary pairs
are individually possible but never in the same group. The three OR tests account for four
of the six pairs and 700 launches. These counts are computational. The omission rule for
arbitrary histories is proved in Lean.

### Extensions for the carrying read

I followed the two missing pairs through. These files are **checked research supplements**.
They are outside the 20 headlines. Consider folding them in before assembly.

* [FullTest](FullTest.lean) proves the exact test for all depths on **full** histories.
  It suffices to separate two possible final W bits in each common group. Necessity follows
  by testing a D+1 date window. For sufficiency, at the first later ambiguity the last D+1
  dates are such a window. This identifies which separations matter without treating the
  right side as freely driven. For any fixed D, all the tested cells depend only on launch
  sites −D through D, so exhaustive enumeration of these sites supplies a finite check.
* [ExtraOmissions](ExtraOmissions.lean) reuses the inverse-row proof via `import all`.
  Write the previous ORs in increasing d order, with a dot for an unrestricted bit.
  The main test is `.1.0..0`. Each of `110`, `.100` and `11..010` also forces
  the eastern bit opposite to the preceding centre on a white date, as soon as the
  required earlier ticks exist. The last one covers both missing pairs
  `001010011/110101100` and `010100011/101011100`. Combining the four tests catches
  all six paired exceptions, with 4,592 affected launches among the 131,072. On the
  seed at ticks 0–179 the union gives 11, 50, 146, 164, 166, 172 and 178.
  These are exact checks on a finite sample. The Lean `reducedAperiodic` headline
  currently uses just the original test.

Please check the separate validity domains of the partner and omission arguments, the
nonterminal boundary, the prefix length for age recovery, and the order of the offset
and cutoff quantifiers. For the research block, try replacing the individual omission
tests with one general predicate. Keep only histories compatible with the recovered
triangle and centre. If their possible next W is unique, omit the bit. The question is
whether one can certify the reduced-mask conclusion uniformly for that predicate, and
which depth or memory the decoder needs. The first difference between realizable
complements and common-group complements occurs at depth eight in this enumeration.
It does not give a minimum depth for a saving.

## Reproduction

* Run `bash verify.sh PIN_CHECKOUT NEW_OUTPUT_DIRECTORY` with the built verifier checkout
  `5fb591588cfa869bfdc47946799b5ddd70a903d1` and Lean 4.35.0. The generator changes the
  import and namespace wrappers. No missing kit modules are copied.
* Portal source 61,280 bytes, SHA-256
  `8c470879e2102fb0df7a01814227a384462e31e0e25c67b83d21733ac4021b08`.
  Stock partial check passed all 20 in order, 387 constants replayed, 61 declarations,
  only standard axioms. Missing-name control failed. Compilation, replay and independent
  `leanchecker` took 2.8, 2.4 and 1.7 seconds respectively.
* The proposed module imports `Rule30Prize`, which publicly imports `Rule30Jen`. On kit
  `946f547` the target passed with warnings as errors, 20/20, 387 constants and 60 declarations.
  The optional application also passed, 1/1, against the isolated S48 kit patch. Both passed
  standalone `leanchecker`. The separate `FullTest` and `ExtraOmissions` modules passed
  the same checks with 1/1 and 3/3 respectively. To reproduce, build the core under
  `Ruliology/CellularAutomata` in a scratch kit first, then compile each supplement
  beside the Lean project root with the built kit in `LEAN_PATH`. There is no catalogue patch or PR at proposal stage.
* The 199-word abstract and essay were preflighted with the existing three-author line and
  a fresh uncached Wolfram build. The 10.3 s notebook had eight outputs, no failed outputs
  or message cells, a matching abstract and embedded source, and one successful kernel check.
  This was a scratch build. Rebuild the notebook and seal the actual packet at assembly.
