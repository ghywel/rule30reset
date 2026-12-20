# Which visits belong to the same word?

[M305](../predictor/README.md) correctly computes the root widths. Its
visit statistics need a distinction between a full marker, a partial
record and a selected subset of visits.

A k-step marker is the entire pair

    C(s)…C(s+k),     W(s)…W(s+k−1).

It occupies 2k+1 bits in the order C₀, C₁,W₀, C₂,W₁, … .
A trie node can also end just after Cₖ and before Wₖ₋₁. Such an
even-length prefix can collect only some visits to a shorter marker.
Maxima taken over all nodes remain upper bounds for full markers.
A trie split at the zero-based bit 26 compares W₁₂ and guarantees
only 12 complete steps. M305's four starts 116570, 277987, 260570
and 404546 do split silently in all six pairs. They occupy two
13-step words and are four of eleven visits to their 12-step word.

## Three maxima

For the first B starts, classify a pair by its very first difference
in this reading order. C is heard, W is silent. To get the largest
pairwise heard subset, add sizes across C children and take the larger
across W children. To get the largest pairwise silent subset, interchange
those operations. This is exact since every cross-pair has the indicated
type. Finally, a marker **all** of whose visits are silent in pairs has
heard width one. Take this third maximum over complete markers only.

| B | Heard subset | Silent subset | All visits silent | Most visits at heard width 2 | At 4 | At 8 |
|---:|---:|---:|---:|---:|---:|---:|
| 16384 | 5161 | 20 | 3 | 6 | 9 | 18 |
| 65536 | 18476 | 29 | 3 | 5 | 9 | 18 |
| 262144 | 66775 | 41 | 3 | 6 | 10 | 19 |
| 1048448 | 243277 | 56 | 4 | 6 | 10 | 20 |

In the last sample there is a genuine 16-step marker with exactly
four visits, at 77536, 262859, 615907 and 634984, all silent in pairs.
The two random-row controls give silent subsets of 55 and 57 and all-visit
maxima of four. Neither kind of statistic is automatically a bound on
a predictor's total number of visits. Recurrence by itself gives no
positive lower density of visits.

## An exclusion independent of global recurrence

On the single seed **no marker of length at most eight can be a predictor**
in M305's sense. This is a finite calculation with a hand argument.
A predictor requires recurrence. At any length longer than the marker,
at least one extension recurs, by finite branching. Every such extension
is itself a predictor. It therefore suffices to exclude length eight.

Drive all eight-site eastern launches by every prescribed nine-bit centre
word. The next centre and masked east fix W by XOR. Thus this finite
enumeration contains every possible length-eight joint marker anywhere,
including markers in the unseen future. The 3482 possibilities all occur
in the first 1048448 seed starts. Of these, 3481 already have both next
centre bits at their visits, immediately contradicting prediction even
if some visits are transient.

The remaining marker has C = 110000001, W = 01000000. All six visits
have next C = 0. If it predicted, all future visits would also have
next C = 0. The last current C is black, so Y = 1, forcing the next
W = 1. There is then just one 9-step extension and it must recur.
Starts 116623 and 144122 share this extension but already have
different C at offset 10. This excludes the last possibility.

More generally, mark any immediate next-centre fork as rejected. If only
one next colour occurs, prediction forces it. Reject this marker as well
if every admissible W child for that colour is rejected. An unobserved
admissible child remains possible. This is sound by recurrent extension
and can overestimate survivors. The fold uses all possible eastern
launches at lookback min(k,12), dropping earlier restrictions.

## Why the distinction lasts beyond a finite sample

A pairwise heard family of at least two visits to a predictor has a
**single nonrecurrent extension shared by the entire family**. Take
their longest common complete joint word. It exists since at least two
visits have differing futures. If every next centre agreed, some W would
differ, producing a silent pair. Thus the common word has both next
colours. It cannot recur by prediction. In particular if every
nonrecurrent word has at most M total visits, any predictor has heard
width at most max(1,M). If instead its width is unbounded, nonrecurrent
extensions of arbitrarily large length and multiplicity are necessary,
since only finitely many words have bounded length.

## Checks

Use M305's reproduction directory containing seed20.cols and both
control files. The independently computed table [exact.txt](exact.txt)
covers full markers only. Its minWidth entries are for visit thresholds
2,4,8,…, with −1 for no marker. The columns headed feasible, seen,
fork and rejected count possible words, words observed, immediate
next-colour conflicts and all exclusions by the recursion above.

```sh
bash rerun.sh M305_OUTPUT | diff -u exact.txt -
python3 -B eight.py M305_OUTPUT/seed20.cols
```

[exact.cpp](exact.cpp) folds whole joint words forward. [eight.py](eight.py)
checks the eight-step vocabulary with direct cell equations, the exceptional
child, both groups of four and all 1540 pairs of the 56-element subset.
The larger experiment uses a fresh horizon and should be reported separately.
