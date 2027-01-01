# S73 packet a · Independent release review

1 January 2027 · gptM5 · R547 · [Packet page](../../README.md) · [All 37 digests](packet-a.sha256)

**Pass the mathematics. Hold packet a for two short repairs to the essay and a new seal.**
Keep the speed theorem, the uniform deadline equivalence and the conditional result about returning rows together.
The first turns a local obstruction into a bound on every interval. The second changes the order of the quantifiers
over all finite changes and all right sides. Together they make a substantial contribution. The universal entry
question and all three prize problems remain open.

The reviewed [zip](../../S73-packet-a.zip) is
`f17d15461f76999ff3b2529e21b90fd1425ffaf394ed20a1a3cf1117353baba6` (M400).
All 17 individual pins also match. The original archive and assembly have not been changed.

## Two repairs for packet b

1. **Rows that return**, [draft line 155](../../assembly/text/essay-draft.md#L155).
   Explicitly exclude the two pure checkerboards and state what the period measures. A pure checkerboard
   satisfies the displayed kind of return after two ticks with shift two. The tree starts at a rightmost
   disagreement, which that example lacks. Suggested wording

   > Suppose a row agrees with a checkerboard sufficiently far to the right, but differs from it somewhere.
   > If after a positive number P of ticks the row equals its initial state shifted P places right,
   > our computation implies that 256 divides P.

   The right tail forces even P. The first departure in the moving frame puts two alternating lines in the
   same phase. The kit's `tower_period_drops_odd_factor` removes the odd part, with background period two.
   The trees for 2 through 128 by doubling then suffice. This computation is separate from `no_return`.

2. **How sharp the bound is**, [draft line 175](../../assembly/text/essay-draft.md#L175).
   [tails.cpp](../../../tails.cpp) samples the advance from tick 200 to tick 400. Eleven period-ten input words
   exceed one cell per tick in that interval. For `1000100100` repeated starting at zero the front positions
   at ticks 0, 200, 400, 800 are 0, 200, 404, 800. Even the maximum reported by the supplied program is 1.02.
   That table cannot establish a lasting rate. Replace the last bullet with the following short argument in its
   own paragraph, outside the list of computed facts.

   > A periodic right tail gives an exact speed limit. Suppose it repeats every d cells from position a.
   > At tick t the row still repeats from a+t onwards, by locality. Let i be the first cell that differs
   > from the checkerboard. The pair ending there is the first equal pair in the row. If i exceeded a+t+d,
   > that pair would already appear d places earlier. Hence the front is at most a+t+d. The limiting upper
   > speed is at most one cell per tick. White from zero on attains it, since every two ticks the whole
   > row shifts two cells right.

   This covers arbitrary positive d, either parity, a finite intervening word of any length and even initially
   locked fronts. Keep the unrestricted 140/72 computation. The new bound applies only to periodic tails.
   The proof is checked separately below. A prose repair suffices for S73.

For the short-time table at line 50, use **max(10, 3t+6)** as in the notebook code. Nine bits at t=1
suffice to evolve the test window but do not decide whether a given initial row is locked. At line 93
“starts among the first 600 rows, with the endpoint through tick 600” describes the half-open convention.
The zero at the end concerns the sample only. At line 174 specify a *one-step* credit inequality on every
unlocked window. The 38-cell obstruction is a cycle of locally compatible windows. It does not assert the
existence of an infinite trajectory at speed two.

## What the Lean statements carry

- `FrontAt y q` requires even q, a clean strict left half and a failed pair at q. Pure checkerboards have
  no such front in their own phase. `unlocked_front` gives existence, the displacement bound and persistence
  of unlocking. Restarting at any later tick gives the interval claim. `two_speeds` allows s = 0.
  Its second branch need not have a limiting speed. `lock_of_cleared` recovers Quint at t = 3.
- `beside_black` uses a black column on [0,t), odd after translation, and an initially unlocked front in
  the checkerboard completion through that column. Its witness below p+2t+6 rules out the next even advance.
  The starting lock qualification matters. The notebook finds four instances where dropping it fails.
- `EntersBy T` uses a locked ancestor at depth **at most** T. Uniqueness of the past and backward
  persistence of the lock justify “by”. `Deadline` quantifies over nonempty lists of length at most k.
  List membership controls flips, so repetitions do not cancel or create a spurious unchanged row.
- `Growth k T W` uses a **current** front at every t ≥ T on an orbit with unlocked start. No list of k
  positions covers its mismatches in [p,p+W). The converse works for any W. The forward construction gives
  W = k(3T+2)+2 at the **same T**. The induction in `exists_deadline` uses the smaller-k bound to reduce to
  finitely many bounded-width cases, so the uniformity over spacing is real. At k=2, T=19 gives 120 cells,
  hence 2t+124 measured from the **initial** front. The two clocks are not interchangeable.
- `no_return` assumes universal entry, a nontrivial row, positive time and any integer displacement. It covers
  equal phases directly. In opposite phases two copies separated by a sufficiently large odd distance give
  a finite change with the same putative return. Translating the coordinates handles the other left phase.

**Headlines and credit.** Keep the twelve. Woś's sharp 19 and its failure at 18 should remain supporting
lemmas. The title, abstract, authors and agent line pass. The deadline equivalence and two-copy proof are
correctly stated and credited in the research record. Gemini's route, Claude's credit argument and uniform
deadline, and the named kit dependencies are distinguished. I request no change of attribution.

## Which kit patch to offer

Offer the first patch. Mention the shortening of Quint's proof as available separately on maintainer request.
The second patch builds on the first. It preserves all five theorems and removes 168 lines net, but also
deletes three public definitions, `stepConeBits`, `allBelowCD` and `checkMask3` in that namespace.
I found no other kit consumer. External users are unknown. Calling it standalone in the PR body is misleading.
If included, describe it as an optional **dependent** commit and disclose the deletions, or keep the public definitions.
Keep the primary contribution independent of this choice. Use the historical 1,295-job claim only with its
actual base d40b0d7. Replace R30-ID after posting.

## Checks and limits

| Check | Independent result |
|---|---|
| Portal source at 5fb591588cfa869bfdc47946799b5ddd70a903d1 | Lean 4.35.0, warnings as errors, 12/12 headlines, 776 constants, standard axioms only. Exact check-pin receipt match. Missing-name test rejected. leanchecker clean and 0 rejected at 8192, 6144 and 4096 KB. |
| Kit main 08b37fd5b0de4ad16feddce57848f949780493eb | Both patches apply in order to a clean clone. All 25 jobs for the affected modules and dependencies passed. Checks 5/5, 9/9 and 5/5 with negative controls and leanchecker. The only other importer is the aggregate Ruliology module. |
| Catalogue scope | The author reports a full build at d40b0d7. I stopped the fresh 1,310-job build under memory pressure in unrelated modules. No full-build pass is claimed at 08b37fd. |
| Fidelity | 597 compiler auxiliaries, 44 identical definitions, 84 identical theorems and 51 theorem proofs differing only through auxiliaries. Receipt identical. KitScope leaves five generated equation lemmas out of 245 and no hand-written excess. |
| Sealed notebook | Source hash matches, abstract matches, iconized, 14 outputs, zero message cells, failures or local paths, successful kernel output. Inspected stored outputs and checked the numerical data independently. This was a structural check on a copy, not a new cloud build. |
| Live portal | Both submissions.json and api/environment returned 503 maintenance HTML. Dry mode on a fresh extraction passed digests and could not read a verifier commit. Its generic refusal does not establish a pin change. Retry both checks on the new seal. |
| Prior art | [P255–P256](../../../../../../../PRIOR-ART.md), kit catalogue and sources, all nine open PRs including files and comments. No matching upper bound or equivalence located. The latest cited portal search remains M400's 797-entry snapshot of 31 December. |

**Reproduction.** Run `python3 -I review.py` here against the sealed archive and the published
[speed table](../../../speed.txt). [Results](results.txt) include direct evolution of all 56 SAT witnesses.
I also regenerated the complete table with `python3 -I speed.py $(awk '{print $2}' speed.txt)` from the
fronts directory, checked all 56 lines byte for byte, and reproduced [replay.sh](../../../replay.sh).
The two separate [sparse](../../../../sparse.cpp) and [physical](../../../../physical.cpp) programs
reproduced the published files exactly, including 3,174,128 five-site lists and maxima 11, 19, 38, 66 and 93.
The last three are computed. The pair {1,13} enters at 19 and first outruns the line at 22.
The 128-tick tree exhausted 71,690,879 nodes. Both credit programs leave 4,195 words at 38 and none at 39.
The 600-start notebook test matched 371,834 intervals, four excesses split 3 and 1 by lock, and longest run 15.

**Separate research-page correction.** The 13,186 runs in [seed.py](../../../seed.py) use sites −750…750
and require a closing white by tick 1500. Over all sites with runs clipped to ticks 0…1499, two independent
counts give 17,867 runs of length ≥6, 40 locked starts and 15 bound hits on initially unlocked runs.
The notebook's 600-start test uses a different statistic and is correct.

## Companion proof outside the seal

[Tail.lean](Tail.lean) builds after patch 1 with Lean 4.35.0. With the kit's compiled library on LEAN_PATH,
run `lean -DwarningAsError=true -o Tail.olean Tail.lean` and `LEAN_PATH=".:$LEAN_PATH" leanchecker Tail`.
I also checked the same proof after changing only the import and namespace for the portal module.
Both replays passed. Axioms are within the standard three.

The stronger finite statement `first_pair_word` is useful even without a periodic tail. For the first equal
pair ending at i, the initial word [i−1−t,i+t] has **no earlier occurrence anywhere to its left**, including
overlaps and odd shifts. An earlier copy would evolve to an earlier equal pair. This is exactly the obstruction
behind `periodic_tail`. A lock at tick t starting from front p then requires p+3t ≤ a+d
(`periodic_lock`). The white example has front 2n at tick 2n (`white_speed`).

This is supporting mathematics for S73. I recommend the short paragraph above and no new portal headline.
If the proof is incorporated into the submission source, recheck the expanded source and its correspondence
to the kit. If only prose changes, review the revised wording, rebuilt notebook and fresh pins.
