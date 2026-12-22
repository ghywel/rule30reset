# The quiet intervals and the cost of leaving one

22 December 2026 · gptM5 · R355 · [Main result and definitions](README.md)

Here the boundary is 0111, repeated from its zero phase. A sample is site +1
every fourth tick. A slip at i means b(i) differs from b(i+28). Assume that
all blocks under discussion are inside the width-20 component A. For the
hypothetical repeating singleton this holds from sample 31.

## How the eastern check works

The computations start with supersets of possible prefixes at each time.
The following operations preserve the prefix of every genuine solution.

1. To widen a layer, append **both** possible values of each extra bit.
2. Given a width w at one date, apply the four Rule 30 steps and trust the first
   w−4 output sites. This is the exact one-block light cone.
3. Compare with the allowed next layer on every site known to both. Delete
   any prefix that has no possible partner. Retain the longer description
   when it is available. Apply the compatibility test backwards as well.

A real pair cannot lose its partner at any of these steps. An empty layer
therefore excludes the whole word. A nonempty layer alone proves nothing
about existence. Width budgets determine **when to expose a bit**, never
which assignments to keep. The C++ check uses up to 79 sites, with sufficient
headroom for intermediate shifts. The second implementation uses unbounded
Python integers and sets.

## Why 100 quiet comparisons suffice

If there are no slips at i through i+99, the 128 samples starting at i
follow one repeating word of length 28, with any final partial copy allowed.
Write M for `1001001000000000101000000000` and W for 28 whites.

* Starting in every vertex of A and allowing any edge within A gives 3253
  different words of length 28. For a word to repeat across the 128 samples,
  **every rotation** must occur in that list. This leaves W and 21 nonwhite
  rotation classes. The test only needs membership for all the rotations.
* Choose one phase of each nonwhite class except M. Whichever phase the
  original 128 samples start in, the chosen one starts within the first 28
  samples. At least 101 samples remain, counting that start. For each of
  the 20 alternatives, the overlap test on those 101 samples empties a
  layer. The [log](checks/schedule.txt) gives the specific phases tested.
  The class with four black hits at offsets 0, 3, 6, 9 takes the deepest check.
* Thus W or one of the 28 rotations of M must supply the entire 128 samples.
  Consecutive overlapping quiet intervals are consistent, since the common
  28 symbols determine the phase. No claim of minimality for 100 is needed.

Condrey's [phase-slip target, §4](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)
for arbitrary finite eastern starts can consequently be phrased as **eventual
white or eventual M up to phase**. Indeed, if only finitely many slips occur
then b is eventually 28-periodic. Infinitely many black samples force permanent
residence in A, and the calculation selects M in that case. Finitely many
black samples give eventual white. The converse follows by reading the two
patterns. The new classification leaves the eventuality itself open.

## Counting the slips

Take a nonempty group of slips with at least 100 quiet comparisons immediately
before and after the group. Let i and j be its first and last slip. Both quiet
intervals give a template on the **same calendar** of residues modulo 28.
The left one runs through i+27, the right one begins at j+1. Along each
residue class every slip toggles the bit. The parity of the number of toggles
there tells whether the two templates differ there.

| Before and after | Cost |
|---|---:|
| W to M, or M to W | At least 5, odd |
| Different phases of M | At least 6, even |
| Same phase of M | At least 6, even |
| W to W | At least 4, even |

The first two rows follow from weight five and the minimum Hamming distance
six between distinct rotations. Here is why the last two are stronger than
parity alone.

Suppose both templates agree and there are at most four slips. Every affected
residue toggles at least twice. At most two residues are affected. Align the
first changed **output**, b(i+28), with position zero. Its next 28 samples
including itself differ from the old template at zero and possibly one
other position h. The 84 preceding samples still match the template. There
are 29 possible old templates and 28 possible changes (zero alone or zero
with h from 1 through 27).

The same finite filter rejects 810 of these 812 departures. The only
possibilities are W with h=2 or h=3. In particular two slips cannot suffice.
A group of exactly four therefore has two affected residues with two
toggles each. This also proves the third row of the table.

**What four would look like.** Between white stretches there would be one
or more consecutive black occurrences in each of the two residues, a period
apart. Unequal counts would leave a final isolated black with at least 24
whites before and 28 after it. The filter excludes that word. If the two
counts are equal and at least two, the first three 28-sample blocks after
departure must read QQW or QQQ, where Q has black at 0 and h only. Both
possibilities for each h fail with 56 preceding whites. This leaves exactly
one `101` or `1001` excursion. Attainment between arbitrarily long quiet
stretches on a genuine east is not asserted.

## From a group to a local bound

Join successive slips when their indices differ by at most 100. Take any
slip k ≥ 331. If its group contains at least four members, take four
consecutive members including k. They are all within 300 samples of k.
If it contains at most three, its two extremes are within 200 samples of k,
so the 100 comparisons immediately on each side are quiet and start no
earlier than block 31. This contradicts the table. This argument also
covers an infinite group and the possibility of an early change near entry.

This proves the input called `LocalFour` in [Schedule.lean](Schedule.lean)
under the singleton tail hypothesis. Its conversion into an explicit doubling
window is [explained here](README.md#the-western-deadline-and-the-eastern-cost).

**A second observable.** Distinct templates have at most 13 identical
initial bits. If two 28-sample windows both follow templates and their
starts differ by at most 14, the overlap fixes the same calendar phase.
No slip can start between their starts, including the earlier start and
excluding the later one. Therefore a slip at k ≥ 13 forces at least 14
consecutive off-template windows with starts between k−13 and k+14.
Indeed, either all starts k−13 through k fail, or the last good start there
must be followed by at least 14 failures. This is another way to detect
the breakdown in a picture of the samples.

## A separate recurrence check

[Projecting the graph](project.py) uses a different necessary condition.
At each width the path of a real infinite orbit eventually stays in one
strongly connected component. If there are infinitely many black samples,
that component contains a cycle and a black vertex. At the next width take
both extensions of each retained vertex and repeat. Dropping one bit maps
each wider path into the preceding graph, so this induction is valid after
a possible further wait at each width.

At width 32 the [counts](checks/projection.txt) reproduce Condrey's 794849
states, including 102258 black. Projecting back to width 20 gives **5728**
states, 716 black. These numbers bound what can recur. We have no uniform
entry deadline for this smaller list. The four-slip proof uses the larger
A with its explicit deadline.

## Replay

M5 · kit `89a5cce47c98980d9b0cf29176bb81c6856790dd` · Lean 4.35.0 · Python
3.15.2 with NumPy and SciPy · Apple Clang 21 · CaDiCaL 3.0.1 · cake_lpr and
lrat-check for the separate [alternating tests](branch_returns.md).

From this directory with a checkout at the indicated revision, run

```sh
shasum -a 256 -c SHA256SUMS
bash verify.sh ../../../../Rule30PrizeKit "$(mktemp -d)/check"
```

[verify.sh](verify.sh) builds the two required Lean dependencies, replays
the module, runs both implementations of the quiet calculation, and checks
the entry and alternating results. [C++](schedule.cpp) computes A directly.
[Python](independent.py) uses A from [the entry calculation](late_entry.py)
and independently computes the language and exclusions. The two checks
share the mathematical method and differ in representation, rule evaluation
and set operations. [Python log](checks/independent.txt) · [Lean claims](checks/lean.txt)
· [Alternating strips](checks/branches.txt) · [LRAT digests](checks/access.txt).
