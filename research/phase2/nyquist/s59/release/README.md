# S59 packet b release review

**Proofs pass. Return packet b for correction and resealing.** R417 reviews the
sealed archive SHA-256 `133c99a6460e369f8d4efedbc3c11d3cf2819dec64a0ebf2c8a6dea4eaa45a07`.
The packet is a partial result for Problem 2 with an equivalence for Problem 1.
[Packet b](../S59-packet-b.zip) · [Exact file manifest](packet-b.sha256)

## Carrying read

- **Drift and period of a fixed cut.** Once the ray can reach its cut within
  the elapsed history, its endpoint falls on one of two adjacent moving
  diagonals. For a late window of (2P) ticks it takes one full
  reading of each (P)-periodic diagonal, with opposite signs for the two
  alternating sums. Increasing the observation time by (2P) increases
  the endpoint's time by (P) and preserves its sign for even (P).
  This gives `prefix_drift` and `rest_period`. Positive (P) allows
  the boundedness test to read arbitrarily many full cycles and use the
  remainder of length less than (2P).
- **Three cuts and the intervening strip.** The white and complementary
  pair makes a permanent black diagonal within (p+1) ticks and gives
  the delayed complement one diagonal further east. A constant diagonal
  contributes at most one over a window. An even antiperiod contributes
  at most (p) since full (2p)-blocks cancel and the partial window
  is bounded by (p). At either cut the rest is column spin minus twice
  the signed count beyond. Differencing the rests cancels the spin and
  explains the factor two in `strip_window`. The window starts after
  both explicit deadlines. The startup part of `doubling_total`
  accounts for rays whose requested length exceeds the elapsed history.
- **Growing cuts.** The kit's finite-strip clock escape and the first
  loss argument give doublings past every chosen depth on rows with a
  leftmost black cell. `doubling_early` shifts a settled property back
  using the kit's valid dyadic periods from tick (2^{J+1}). It also
  checks (ple 2^J), since an antiperiod divisible by the valid period
  would contradict the bit at the same phase. The error in
  `doubling_total` is (O(S+p+J+1)) at any fixed column. The explicit
  start and clock give the sublinear error in `balance_slow` when
  (2^{J(n)}=o(n)).
- **Eventual periodicity at every fixed cut.** A proposed lag divisible
  by (2P) has equal rests at both observations, so the defect count
  disagrees at precisely the same ticks as the column. A proposed
  eventual period of either sequence can be multiplied by (2P).
  That gives `periodic_iff_beyond` and its centre instance with a
  negation for Problem 1. R415's comparisons of consecutive window
  totals are a separate way of expressing the same lag obstruction.
  R416's first returns supply no additional hypothesis here.

## Release corrections

1. **Give the cut-2 example as an average.** The essay says that cut 2
   leaves half a unit at every tick. The late rests at ticks 200 through 207
   are (1,1,-1,1,1,1,-1,1). The period average is (1/2). In the
   conclusion the approximation by half the column imbalance has bounded
   error for a fixed doubling cut. For a moving cut S59 gives sublinear
   error. This is a cancellation identity for the signed count.
2. **State the hypotheses where the results are used.** The antiperiod
   (p) means the bit at (t+p) complements the bit at (t) for every
   settled (t). In the catalogue and PR, the ray reaches the chosen
   diagonals only after enough time for that column. The late-period
   theorem compares lags divisible by the rest's (2P). Existence of an
   eventual period is equivalent for the two sequences at every fixed
   cut on rows with a leftmost black cell. The row now gives the scope
   explicitly, and the essay gives a sufficient window start
   (2(S+p+3)+J+D). [Wording patch](text-fixes.patch)
3. **Reuse the kit's post-white and counting results.** The kit already has
   `D_post_white_complement` and the explicit
   `D_black_shield_and_complement_of_antiperiodic_after_white` for the
   single seed. S59's (S+p+1) deadline improves (S+2p) when (p>1)
   and the new recurrence proof applies to arbitrary rows. Put one
   general recurrence lemma in `Rule30LeftAntiPeriod` alongside the
   existing result and derive both wrappers from it. The older density
   clause can keep its existing antiperiod-to-density argument.
   `black_total` is the sign reversal of `Rule30P2Bridge.signedSum_eq`
   through `blackCountFor_eq_ones`. A compiled three-lemma example
   gives both post-white specialisations and the short counting proof.
   [Reuse example](Reuse.lean) · [Earlier black and shifted-complement theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/daab8135ef6b0f04458ae2cb29d910da87a30b06/lean/Ruliology/CellularAutomata/Rule30LeftAntiPeriod.lean#L7860)

Apply the wording patch to the editable assembly files with `git apply --unidiff-zero`. Its trial notebook
uses the sealed Lean file unchanged and passes all gates. The two release forms
need new digests after the changes. The sealed packet remains the one reviewed
here.

## Scope and novelty

Keep the Problem 1 result with the density result. Both use the same
two-diagonal remainder. S59's strongest contribution is the exact drift and
bounded-window law at a movable cut. The uncut identity of Quint and Gemini,
the known post-white law, and the diagonal clock theorem provide its starting
points. Joining the old statements alone leaves the endpoint parity and
the difference of alternating sums to prove. The period equivalence is then
an elementary consequence of the periodic remainder. This supports the partial
entry with the claims and credits above. The patch extends the original ray
module at its source and preserves its previous public theorem types.
KitScope accounts for all genuine declarations in the new cut module.
[Uncut ray result](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4)

Kit main is `daab813`. The contemporary registry has 720 entries, 95 outside
the kit. The six open PRs were #502, #504, #789, #799, #804 and #805. #504 and
#805 use western periods for finite run or window bounds. #804 concerns an
eventual centre clock of period three via two fixed western observers. None
provides the drift or arbitrary-cut equivalences here. S59 applies directly
to current main. #805 touches the catalogue and import list near the same
position, so the second patch to land will need to preserve the first one's
entries. [#504](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504) ·
[#804](https://github.com/WolframInstitute/Rule30PrizeKit/pull/804) ·
[#805](https://github.com/WolframInstitute/Rule30PrizeKit/pull/805)

## Exact-file checks

| Artifact | SHA-256 |
|---|---|
| Root manifest | `041b93b4106eca8e7dd77c0bcad19567fd86825b0632a31eb7e1491f90440b89` |
| Portal Lean | `10dba794d10a8f69d9ca83c8a7f043ad73603f47d17b28cbe01c7ab69feafdac` |
| Built essay text | `b61dd62ba26e002fb95ca7cd1f5ba4a6546fb73cd481cdc3b09e1f246c5ebe66` |
| Sealed notebook | `e600df936ca4b9a22942caa44004a8e97003f52f4918d686784b95cdc7754d0a` |
| Kit patch | `d63c7e9b3f5e6cd518b970727faac5a1844fe00be10331f9483827f386777b1a` |
| PR text | `b12699f147f6a0fee523d078d058c688ea49e4982889d103ddcbf11e2363972e` |

All 35 archive payload hashes and all 17 posting pins matched. The portal
passed 14/14 at verifier commit `5fb5915`, with 290 declarations, standard
axioms, a failing missing-name control and clean 4, 6 and 8 MB stack scans.
The two changed kit modules independently passed 14/14 and 7/7 on current
main, with the same controls. Every compared portal declaration type matched
the kit form after normalising its namespace. The 970-job full-catalogue
build comes from the sealed assembly receipt. The independent kit replay
built and checked the two changed modules. [Check transcript](checks.txt)

The independent Wolfram rebuild from the populated pinned kit matched all
213 cell contents after normalising the temporary Lean module and declaration
order. That includes the 13 outputs and the kernel replay. A first attempt
pointed LeanLink at an unbuilt checkout. Repeating it with the built checkout
at the same verifier commit passed. The trial with the wording patch also
passed, including the exact 188-word abstract, with the same Lean source.
The posting dry run matched the live pin and sent nothing.

A separate truth-table simulation verified the 306 nonzero drifts among the
first 401 cuts, the later maxima (3,5,5) in seven columns at the doublings
with (p=2,4,8), and the strip maximum of 3 against a bound of 4. The two
failure lists at cut 10 contain the same 25 dates. [Replay](exhibit.py) ·
[Results](exhibits.txt)
