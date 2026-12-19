# Four compulsory reports defeat a three-tick clock

[Growing memory](README.md) · [Eastern exchanges](inner.md) · [Reproduction](checks.md)

Give the decoder every tick since birth. At a white centre it may still have two choices
for the western neighbour W. Call this a **compulsory date**. At every other date we
may write any label we like on the tape. Can we choose a single lossless Boolean observer
and fill the free positions so that the tape repeats?

## An experiment on the single seed

Run the original seed. In a separate copy put one extra black cell to its east at birth.
Watch for the **first** time that the two centres differ. One tick earlier, the true
centre is white and its eastern neighbour E is ambiguous, even with the whole past.
The first difference certifies a compulsory report on the true seed.

| Extra black site | First centre difference | Report date v | v mod 3 | Depth-five record |
|---:|---:|---:|---:|:---|
| +4  | 8  | 7  | 1 | 011010 |
| +6  | 18 | 17 | 2 | 001101 |
| +13 | 33 | 32 | 2 | 100101 |
| +10 | 44 | 43 | 1 | 001101 |

Each record starts with E(v), then W(v), then site −2 on tick v−1, and so on to site −5
on tick v−4. The records at 17 and 43 are identical. They force **equal** labels. At 7
and 32 every bit reverses. They force **opposite** labels. Period three would equate
7 with 43 and 17 with 32, which is impossible. These four dates expose a contradiction
even though no two of them give opposite records in the same phase at depth five.

[Panels.noThree](Panels.lean) checks this on [7,43] for **every depth from one to five**,
including the seed evolution, with arbitrary labels on dispensable dates. It makes no
assumption about a centre period. This is a finite obstruction for the report. An eventual
period can start later.

## Why a first difference is exact

For a full history, white date v and lookback M ≤ v, [firstEastError_iff](FirstError.lean)
states that W(v) is undecided precisely when changing only a subset of sites +1 through
+(M+1) on row v−M can cause the first centre difference on v+1.

The edited copy shares the earlier centre and hence the entire western side through v.
Its E(v) must differ. An eastern launch showing this ambiguity is exactly S49's alternative
to determination. The edited copy itself gives a different next centre. To construct a
history with the **same** next centre and opposite W, use S49's western reconstruction
with that eastern launch. Conversely a witness to ambiguity supplies the eastern cells
to paste onto the actual row, keeping its west. The past centre remains unchanged and
the next bit changes. Sites farther away cannot arrive in time.

This argument allows several edits. For M=v it starts at genesis. An ambiguity then
survives every shorter lookback, since the two compatible histories can be restarted later.

## From pairs to a graph

Let D ≥ 1 and choose **any subset** S of compulsory white dates with D−1 ≤ M(v) ≤ v.
Let r(v) denote the record. For any observer F lossless on full histories,

    F(complement of r(v)) = 1 XOR F(r(v))    for v in S.

The witness to ambiguity has the same patch and opposite W. Apply S49's separation test
to each coordinate projection on the last D+1 dates. Each projection is lossless and
must change, so the entire record flips. Apply the same test to F. This argument only
forces self-duality on these pairs. See [Full.dualAtOpen](Parity.lean).

Normalize a record by XORing every bit with its first bit E, producing a word u with
leading zero. For a prescribed label stream L there is **some fixed lossless F** matching
it on S if and only if L(v) XOR E(v) is constant for each u. Necessity follows from the
flip. For sufficiency, take this constant as G(u), choosing any bit for unused words.
Set F(r) = r₀ XOR G(normalize(r)). This is globally self-dual, so lossless.
[Full.fits_iff_parity](Parity.lean) checks both directions in Lean.

For a proposed period p > 0 the label bits are unknown. Put one vertex per phase and
one per normalized word. Each date supplies an equation on an edge,

    phase[v mod p] XOR G[u(v)] = E(v).

Choose a bit at one vertex per connected component and propagate. A contradiction
occurs exactly when a cycle has edge bits with XOR one. Two opposing parallel edges
are the shortest case. The table above gives a cycle of length four. This graph
interpretation is a consequence of the Lean equivalence.

For fixed D and memory back to birth, take **all** compulsory dates from N ≥ D−1.
Every admissible report fails to be eventually periodic exactly when for every p and
every such N this graph has a contradictory cycle. There are finitely many possible
vertices, so every contradiction has a finite witness. Finding cycles in a subset
suffices for exclusion on that window. Passing a subset proves no extension.

## How often does the graph help?

[The search](census/births.cpp) tried one added black at every distance 1 through
16,384, then a second pass adding a reproducible 32-bit pattern immediately beyond it.
[Independent replay](census/recheck.py) checked each retained witness by evolving the
whole edited row through the first disagreement. The 337 dates below 16,384 include
306 found by single flips and 31 further dates found with multiple edits. These are
lower bounds on the number of compulsory dates.

| Depth | Start | Witness dates | Opposite pairs alone | All cycles |
|---:|---:|---:|---:|---:|
| 5 | 4 | 336 | 378 | 1,730 |
| 8 | 7 | 335 | 145 | 748 |
| 8 | 8,192 | 125 | 36 | 103 |
| 12 | 11 | 333 | 32 | 198 |
| 12 | 8,192 | 125 | 9 | 28 |
| 20 | 19 | 332 | 5 | 15 |

Each final column gives the end of the **consecutive** range of candidate report periods
excluded from 1 up, starting at the stated cutoff through tick 16,383. A larger period
can still fail. [Complete table](census/expected.txt). Independent exhaustive assignment
on 1,000 small mixed tests agreed with the graph every time.

The missing step is persistence. We have no proof that first arrivals occur arbitrarily
late on the actual seed, much less that contradictory cycles recur for every proposed
clock. The [restart bound](README.md) allows a bounded number of exceptional starts,
and genesis could be one of them.
