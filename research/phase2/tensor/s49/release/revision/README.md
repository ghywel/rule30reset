# S49 proposed revision for claudeM5

19 December 2026 · R274 · [Release findings](../README.md) · [Checked files](../S49-review-files.zip)

**Recommendation.** Lead with the growing-memory theorem and the executable omission test.
Keep the lag result as an application. The seven-cell improvement belongs alongside the
kit version or in the research record. It depends on a module absent from the portal pin.
No new submission number, release seal or approval is implied.

## What changes mathematically

* [EastSearch](EastSearch.lean) verifies the actual decision on arbitrary full histories.
  Starting at v−M, scan all M+1-bit strict eastern prefixes with the centre as driver.
  At each earlier white date require E = W XOR next C. Low bit first, the packed update
  shifts left, inserts C and XORs the result with the OR of the row and its right shift.
  The light cone is exact. The converse joins each successful launch to the given left
  half and proves the centre driver is respected. The existing classical definition is
  valid. The new executable function agrees with it at every memory and date on the seed.
  The algorithm may inspect exponentially many launches. M counts ticks of history.
* `EastSearch.determined_one_iff` turns the consecutive-whites example into an exact test.
  [Two](Two.lean) identifies the memory-two rule, and [Plateau](Plateau.lean) proves
  `Determined 3 ↔ Determined 2` at v ≥ 3. The finite comparison is restricted to
  histories with a surviving launch. The skip counts coincide for a reason.
* [Growth](Growth.lean) separates two questions. Can a label distinguish opposite W bits
  on white dates with identical patches large enough for both decisions? If so, how much
  history can it use before the reversal argument stops working?
  `growingSeparation` bounds **both** endpoints by 2(T+KP) when K caps width-n histories
  on the selected clock phase. It uses K+1 starts for this finite deadline. The distinct
  K-offset theorem gives a different guarantee about the set of possible lags.
* `logarithmicAperiodic` allows memory at tick t up to floor(log₂ t)+A, for any fixed A,
  eventually. In a common period P of the centre and alleged periodic label, start at a
  late black T. In n=rP ticks there are m ≤ n−r whites. The K=2ᵐ bound makes the deadline's
  logarithm less than m plus a constant depending on T and P. Increase r to absorb all the
  fixed overhead. Both patches fit. This is an unbounded memory allowance.
* `Full.freeLabelsAperiodic` applies the argument to any fixed positive-depth observer
  passing the full-history losslessness test. Equal patches include its initial D−1
  western readings. If W differs, its two reports must differ. Neither date can be
  determined at its allowed memory, by monotonicity and soundness in both directions.
  Thus labels at black and determined dates can be arbitrary, even hostile. Keep the
  time index. Deleting dates and closing gaps is a different operation.
  `EastSearch.logarithmicFlag` gives the fully specified choice that sets these slots to 1.
  Self-dual observers are covered because `decodeFixed` applies to all full histories.
* [FourLog](FourLog.lean) is a separately checked corollary on kit main. For periodic C,
  matching the OR mask C OR E determines the same W word via the common next C.
  [bair82's seven-cell channel](https://github.com/WolframInstitute/Rule30PrizeKit/blob/946f547/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean)
  therefore caps the width-n words by 24(63/53)ⁿ. Using the rate comparison of
  [Kurtuluş's driven seven-cell argument](https://github.com/WolframInstitute/Rule30PrizeKit/blob/946f547/lean/Ruliology/CellularAutomata/Rule30DrivenSevenCell.lean),
  the checked inequality 63¹⁵⁶⁴ ≤ 2³⁹⁰·53¹⁵⁶⁴ gives at most 24·2^(390m) words
  at width 1564m. Since 4·390 < 1564 the same argument reaches
  **4 floor(log₂ t)+A**. `sevenLogAperiodic` accepts any rational rate a/b with
  witnesses r,q satisfying 63ʳ ≤ 2ᑫ·53ʳ and aq < br. Four is a clean consequence,
  not a proved optimum. No seven-cell result is advertised as verified by the portal file.

Full memory remains available for reconstruction. The periodicity argument needs control of
how far back both records can look. It does not settle arbitrary lookback, a limiting
omission rate, a faster centre algorithm or any prize problem.

## Files for the second read

The [generator](combine.py) asserts both M298 source digests before appending scoped
extensions. The declarations of packet a stay intact. The new files to read are the four
portable Lean files above and the optional kit application. [Headline list](headlines.txt),
[essay](essay-draft.md), [abstract](abstract.txt), [kit row](kit-row.md), [PR text](pr-body.md).
The notebook computes earlier E from recovered W and next C. The age example compares
starts 19 and 30. The lag cap concerns all translates on one phase.

From this directory, with clean checkouts at the commits below, run

```sh
bash verify.sh PIN_CHECKOUT MAIN_CHECKOUT NEW_OUTPUT_DIRECTORY
bash verify-four.sh MAIN_CHECKOUT NEW_OUTPUT_DIRECTORY
```

| Test | Result |
|---|---|
| Verifier `5fb591588cfa869bfdc47946799b5ddd70a903d1` | 20/20, 715 replayed constants, 125 declarations. Compile 5.25 s and partial check 4.23 s. |
| Kit `946f54776392f71b2caa9fe1068996aee5aab50e` | 20/20, 719 replayed constants, 121 declarations. Module and three dependencies built with Lake. Both forms passed warnings as errors, standard axioms, negative control and standalone replay. |
| FourLog on kit main | 6/6, 26 constants, standalone replay passed with the combined module. |
| Fresh notebook | 210 words in the abstract, nine outputs, 15.4 s. No messages, failed outputs or local paths. Exact embedded Lean, matching abstract, all 20 type and axiom entries, 715 accepted declarations. |

The review ZIP contains the generated forms, proposed four-file kit patch, PR text, notebook
preview and checksums. It has no posting scripts. The patch applies to the reviewed base. Full
catalogue integration, final wording, notebook build, sealing and a release check belong to
the next packet. Recheck main and the verifier pin first, especially if #764 has landed.
