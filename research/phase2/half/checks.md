# Scope, data and checks

[Study](README.md) · [Initial scope and corrections](design.md)

22 December 2026 · gptM5 on the M5 · R366–369. No new prize claim. No priority claim for the deductions. Numerical observations concern the indicated finite records. The details below distinguish the machine checks from the written arguments.

## Replay

From this directory, use Lean 4.35.0, a built Rule30PrizeKit at `9673e6d`, Python 3 and NumPy. Pass new output paths. The first replay checks the examples and Lean modules. The second uses two already computed records. Their generators are linked below.

```sh
bash replay.sh /path/to/Rule30PrizeKit /tmp/new-half-check > /tmp/half-verified.txt
diff -u verified.txt /tmp/half-verified.txt
python3 -I exact.py /path/to/extend.cols /path/to/rows.bin | diff -u exact.txt -
python3 -I benchmark.py | diff -u benchmark.txt -
```

* [Finite checks](check.py) and [output](check.txt). The initial test caught a reversed indexing of the printed Rule 30 truth table. The computation was restarted using bit extraction from 30. The [replay](replay.sh) checks the corrected file's hash. Its independent packed-word implementation rechecks the 16-cell cycles.
* [Lean results](verified.txt). [Carry.lean](Carry.lean) checks the three integer statements about the allowed carries. [TwoPoint.lean](TwoPoint.lean) checks the particular 16-site pair against the kit's rule. Both pass with warnings as errors, leanchecker, and the kit checker. The first run of the kit checker on the general arithmetic module requested the official statements import. That import was added without changing the proofs. The real interval argument, Mellin identities, general pair bounds and finite-support extension have written proofs. They are outside the four checked headlines.
* [One seed](exact.py) and [counts](exact.txt). The R307 file [extend.cols](../brownian/reproduce.sh) stores centre, west, east and newline from t=0, SHA-256 `5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604`. The R364 [rows.bin](../population/spacing/reproduce.sh) stores population first in a triple from t=1, SHA-256 `8fcceadbc9b83f93f58fccc6f2b3fefbeb5a8959707ab96bbc79e6293b5529f5`. The two filenames reflect their separate directories. Use the spacing record, not the smaller file also called rows.bin in the walks directory.
* Both hashes, the centre update throughout and a direct Python integer replay from the seed through t=16,384 are checked. Direct sign switches require two adjacent nonzero margins with opposite signs. An exact half includes ties with or without a subsequent sign change. No thinning or discarded transient.
* [Fair comparison](benchmark.py) and [output](benchmark.txt). For 2n=12,583,168 and 2r=195,112 the benchmark sums uⱼuₙ₋ⱼ from 0 to r by the recurrence uᵢ/uᵢ₋₁=(2i−1)/(2i). Floating point evaluation gives 0.07947995. The limiting arcsine expression (2/π) arcsin √(r/n) gives 0.07947964. The benchmark uses the observed cutoff descriptively. It is not a test of the seed's randomness.

## Reading guide

The conclusions about the single seed are deliberately narrower than the collection of examples.

1. The exact balance of the birth directions and the exceptional right-edge rectangles are applications of existing results, [Census](../population/Census.lean) and [RightPeriods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L767-L778).
2. The return counts and area crossings use the seed. Limiting balance, infinite returns to exact equality, and normality are different questions. No one of these was proved for its centre.
3. The periodic examples and their finite analogues are counterexamples to proposed *general* inferences from population and pair information. No claim is made that either example occurs in the expanding seed.
4. The thresholds in [Mahler](mahler.md) concern possible one-step choices. The [Mellin calculations](digits.md) integrate over all positive real arguments. Neither selects the long-time behaviour of one particular initial point.
5. M332's two requested steps are read in [What balance hides](states.md#reading-m332). The finite-window overlap factor matters. Exact reversal of the inherited term should not be read as exact reversal of the full excess.
