# How much of the Bayes error can single flips witness?

On a fair physical cone, group starting rows by the observed pair at sites −1 and 0 over ticks \(0,\ldots,t-1\). In each group put rows with a white next target on one side and those with a black next target on the other. Join two rows if they differ at exactly one initial site \(j\in\{1,\ldots,t\}\). A matched pair forces exactly one forecast error. The best source selected solely from the observed word supplies one such matching. Allowing different sources on different disjoint pairs can yield a larger matching.

**The first failure of complete matching occurs at five ticks.** All minority starts are matched at \(t=1,2,3,4\). At \(t=5\), the two deficient past words account for four unmatched starts. At \(t=8\), maximum matching certifies 18,328 of the 18,936 unavoidable errors, or \(2291/2367=96.7892\%\). Choosing a single source for each past word certifies 15,740 at that horizon. Counts use one edge per forced error. [Exact cone counts and Hall witnesses](first-hit-matching.tsv) · [Frozen code](first_hit_matching.py)

| Past ticks | Best one-source-per-word count | Maximum matching | Bayes errors | Deficient past words |
|---:|---:|---:|---:|---:|
| 1 | 4 | 4 | 4 | 0 |
| 2 | 8 | 8 | 8 | 0 |
| 3 | 28 | 32 | 32 | 0 |
| 4 | 100 | 104 | 104 | 0 |
| 5 | 340 | 380 | 384 | 2 |
| 6 | 1,196 | 1,380 | 1,424 | 6 |
| 7 | 4,328 | 5,020 | 5,104 | 12 |
| 8 | 15,740 | 18,328 | 18,936 | 46 |

## An isolated minority seed

Start with black sites \(\{-3,-1,2\}\) and white elsewhere. The observer reads **10, 11, 10, 11, 00**, followed by a black centre at tick five. Among the 4,096 fair starts on the twelve-site cone, exactly 14 give this word and a white answer, while 10 give the same word and a black answer. Eight of the ten black starts can be matched. The seed above has no white neighbour even when the past-word constraint is dropped.

| Flipped eastern sites | Paired observations at ticks 0 through 4 | Target at tick 5 |
|---|---|---:|
| None | 10, 11, 10, 11, 00 | 1 |
| 1 | 10, 10, 10, 10, 00 | 1 |
| 2 | 10, 11, 10, 10, 00 | 1 |
| 3 | 10, 11, 10, 11, 00 | 1 |
| 4 | 10, 11, 10, 11, 00 | 1 |
| 5 | 10, 11, 10, 11, 00 | 1 |
| 2 and 3 | 10, 11, 10, 11, 00 | 0 |

A joint flip of sites 2 and 3 is therefore a smallest perturbation on the eastern inputs preserving this history and changing this target. The checked statements use the ordinary full line and the finite seed above. A separate scalar iteration on the shrinking interval verified the table and the class counts. [Lean trajectory certificate](AdaptiveMatchingWitness.lean)

In Boolean-function terminology this is zero pointwise sensitivity on the five eastern inputs and a sensitive block of size two, with the additional requirement that the observed history is preserved. Western inputs are fixed throughout this comparison. The general distinction between sensitivity and block sensitivity is classical. [Definitions and historical references](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.61/LIPIcs.MFCS.2026.61.html)

I444 registered the code before the run. Its prediction put the first failure at four ticks, one tick early. Its prediction of more than 90% but less than full coverage at eight ticks held. The program independently verifies maximality by exhibiting a vertex cover with the same size as the matching. Its smallest failed word has a Hall witness consisting of one isolated black start and no neighbours. The finite data do not establish a limiting matching fraction or entropy rate.
