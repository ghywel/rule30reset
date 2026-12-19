# Proofs and finite checks

[Results](README.md) · 19 December 2026 · private research

## Lean replay

From this directory, supply a built kit checkout with the original #765 commit
fc680a661c7507ccaac806bb9787c053026c90d5 in its git objects, kit dependencies
built from main 95a302d, Check.lean and Lean 4.35.0. [verify.sh](verify.sh)
reads the original module with git show and verifies its digest. It builds a
fresh, isolated import tree, excluding both versions of the diagonal files.
It rechecks the original source, three files from [R278](../growth/README.md)
and the [four-log extension](../s49/release/revision/FourLog.lean). This run used
the dependencies in the local revision checkout at 056463a. These experiments
are pinned to the original, larger API. They are separate from the #765 revision.

```sh
out=$(mktemp -d)
bash verify.sh /path/to/built-kit "$out/lean"
```

All eleven modules passed with warnings as errors, standalone leanchecker,
and the kit's Check.lean in partial mode, 34 named checks, 376 replayed constants
and no new axioms. Individual JSON reports and replay logs are under the output
directory. Counts include supporting declarations.

| File | Named | Replay | Content |
|---|---:|---:|---|
| [Universal](Universal.lean) | 4 | 28 | Fixed graph for all periods, tail criterion for a given F |
| [Chain](Chain.lean) | 4 | 32 | Complement components and exact existence criterion |
| [Scheduled](Scheduled.lean) | 1 | 2 | Exact phase-dependent criterion |
| [Direct](Direct.lean) | 3 | 24 | Fixed opposite pair and varying observers under logarithmic memory |
| [Pivotal](Pivotal.lean) | 4 | 63 | Late first-error events and individual switches after preparation |
| [Physical](Physical.lean) | 2 | 12 | Shared residues and physical graph for memory since birth |
| [Cycle](Cycle.lean) | 2 | 30 | Shortening directed cycles of starts |
| [Twins](Twins.lean) | 5 | 43 | Two companions and a date missed by single seed edits |
| [TwoBack](TwoBack.lean) | 1 | 21 | Exhaustive two-step classification |
| [Merger](Merger.lean) | 2 | 26 | First coalescence forces black exterior and periodic ancestry |
| [Six](Six.lean) | 6 | 95 | No depths 1–6, exactly two single omissions at 7, no omissions needed at 8 |

The path length, infinite compatible prefixes, average-memory refinement,
one-omission clock uniqueness, rank and escape estimates, Baire observation
and forbidden-word arguments are by hand. The searches below are computations.

## Reproduction

Use an ordinary Python 3 with assertions enabled and a C++17 compiler.
The C++ search is optional for auditing the witnesses. Python reads each retained
edit and replays the actual launch all the way from birth with unbounded integers.

```sh
set -eo pipefail
out=$(mktemp -d)
python3 -B cuts.py | diff -u cuts.txt -
python3 -B companions.py
python3 -B mergers.py | diff -u mergers.txt -
c++ -O3 -std=c++17 probes.cpp -o "$out/probes"
"$out/probes" 8192 < tails.txt > "$out/edits"
diff -u edits.txt "$out/edits"
python3 -B network.py | diff -u numbers.txt -
python3 -B six.py | diff -u six.txt -
```

### Exhausting the launches that join the seed

A companion agrees with the seed centre forever. We search the smaller set
that also reaches **the entire seed row** by a given date. If the first such
merger is T=d+2, the exterior at T−1 must be black. Indeed adjacent white
outputs force a constant tail and a white predecessor tail would reconstruct
the seed row uniquely by going left. Apply Molina's kit theorem
`Rule30PeriodicRightPreimage.black_image_ancestry`. The initial east from
+1 repeats with period dividing 3·2^d. [Merger.lean](Merger.lean) proves the
implication even without centre agreement before T. A first merger at tick one
forces the original seed by the same white-tail inversion.

[mergers.py](mergers.py) avoids trying every word of that length. At time i+1
keep sites 0 through i+1 explicitly, followed by a periodic output block. Scan
the block from right to left. For output b the parent-pair map is

    (c,r) ↦ (b XOR (c OR r), c).

The composite over a block acts on four pairs. At a block boundary the input
pair has arbitrarily deep preimages under this map, so it is on a cycle of
length at most four. Each point on a cycle has exactly one predecessor on a
cycle. Thus trying all four pairs and walking to first return exhausts all
infinite lifts, including changes of spatial period. Scan the finite output
prefix back through +1 and require the seed centre at i and the correct +1
input when the centre is white. These checks give the whole nonpositive half
by forward induction from the stipulated initial west. The code verifies the
forward evolution independently and exhausts the period bound directly at T=2,3,4.

[mergers.txt](mergers.txt) gives target tick, number of launches, largest
intermediate set and longest primitive period. There are 3 by tick 2,
10 by tick 12 and **19 by tick 28**. At tick 256 the same 19 are exhaustive.
Once merged, a row stays merged, so the equality covers every intermediate tick.
The largest period seen at birth is 24. Larger merger times and companions
that never merge are outside this computation.

### What single edits buy

[tails.txt](tails.txt) lists the 19 repeating words from +1. For each, flip
each of sites 1 through 8192, and record the first centre discrepancy through
tick 8192 if one occurs. [probes.cpp](probes.cpp) tries 155,648 switches.
[edits.txt](edits.txt) retains one certificate per report date v, giving v,
the word and the one-based site. The empty east is tried first. 187 dates come
from it, and another 72 from companions. The hypotheses for the physical
theorem allow still more launches, including finite preparation.

[network.py](network.py) checks the certificates and computes the consecutive
**report periods** excluded starting with one. [numbers.txt](numbers.txt) gives
depth, first tick, retained count, empty-east bound and combined bound. Last
tick 8191, fixed observer. The next period passes the necessary test on the
retained sample only. Other compulsory dates may still rule it out.

| Depth | First tick | Empty east | All 19 |
|---:|---:|---:|---:|
| 5 | 4 | 626 | 1037 |
| 6 | 5 | 418 | 897 |
| 7 | 6 | 316 | 619 |
| 8 | 7 | 258 | 479 |
| 8 | 4096 | 31 | 70 |
| 12 | 11 | 57 | 118 |
| 16 | 15 | 6 | 27 |

[six.py](six.py) compares graph traversal, parity propagation and exhaustive
colouring on 500 random systems, with fixed seed 30. At depth seven and period
877 the shortest contradictory path on the retained sample needs 13 phase
links. Further compulsory dates could shorten it. For the small period-five
example we can bound **all** unseen compulsory dates from above by testing
every length-ten eastern continuation at lookback nine, shortened near birth.
Even this superset of 15 dates needs three links at depth six. The script also
checks both depth-seven tables, the lookback threshold and the depth-eight fit.
See [six.txt](six.txt).

The other two controls are [small forbidden words](cuts.md) and
[period-three companion probes](companions.md). SHA-256 of the input and witnesses follows.

```text
814856d986143c6ae61ac629589cb31599366aeee47bef338dad79e5a6b8dd90  tails.txt
fc3b8c631994f3007077bf98f15d576d17933dfb66a4ca9f6e280dac1668cbee  edits.txt
8139ede13c2799ae54d3b551032fff3a89047270280b8fa11b33798774194997  six.txt
```
