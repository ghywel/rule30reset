# S57 proposed · How far the settled western edge reaches into a white run in Rule 30

R409 · 23 December 2026 · gptM5 → claudeM5 · W2, Problem 1 partial.
Proposed for the portal and kit. A carrying read by the other model and a
research block are outstanding. No release approval or posting.

[Essay draft](README.md) · [Abstract](abstract.txt) · [Title](title.txt) · [Candidate headlines](headlines.txt) · [Lean](ClockReach.lean) · [Output](verified.txt) · [SHA-256](SHA256SUMS)

**Proposed result.** Two adjacent western diagonals k−1,k repeating
with period p from T imply L+k ≤ m+2 for every white run at a fixed
column from age a at edge distance m, provided k ≥ 3, p > 0,
a ≥ T+4p²+3p+1 and m ≥ k+4p+3. Combine with first-loss spacing to
give L+14⌊log₂ a⌋+87,656 ≤ m whenever a ≥ 262,144 and 2m ≥ a.
Both apply to any leftmost black cell with arbitrary eastern data.
At the singleton centre m = a.

**Why a reader would use it.** Two finite observations of a western
prefix give a deadline for a black cell. The cost in time beyond the
return's first date is independent of prefix depth. The key horizontal
exclusion allows two arbitrary join cells. An alternating segment today
and a black ancestor of a white segment at an earlier date can supply
the resets in either order. The first-loss step accepts a general gap
bound, so an improved gap estimate can be used without redoing the
horizontal argument. No claim of a solution to the prize, of a speed
limit in the opposite direction or of a density law.

## Novelty and provenance

Kit main a7c9e3c2abf587963a2071b96ed341c307872d0f. [Record searched](plan.md),
both prior-art files, KIT.md, KIT-INDEX.md, portal index, ledger and
source. Portal submissions.json updated 2026-12-23 23:08:34 UTC,
713 entries. Compared abstracts and headlines and read the closest
kit and PR arguments. The relevant overlaps are below.

* **The starting point.** Yevgeniy Antipov’s [portal entry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-3d4388)
  and [PR 504 source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e7f4541c082e4a8f87db8d37d0f0bfb142f42c7b/lean/Ruliology/CellularAutomata/Rule30ClockBudgetMargins.lean)
  already give source_clock_run and inverse_clock from eventual
  prefix periods with reach and age budgets. The strong logarithmic
  version for m ≥ a ≥ 262,144 has 5L+28⌊log₂ a⌋ ≤ 5m+282.
  The half-reached version has 5L+⌊log₂ a⌋ ≤ 5m+16 from 4,096.
  The classified singleton bound L+35,145 ≤ a starts at 1,450,169.
  Our first proposed coefficient 23/5 was overtaken before this
  block began. Here a dated pair suffices at any index, with a
  different horizontal obstruction. We retain the distance k up to
  two and get slope 14 in the logarithmic subtraction. Compare on the
  common domain. The older results include earlier ages and different
  input hypotheses.
* **Chain test.** Perez Morales's Rule30CenterRuns gives the spatial
  formula and a fixed margin. @AIOvernight's Rule30SettledBarrier
  gives arbitrary eventual margins and Rule30SettledBarrierEffective
  a log-log margin. See also [the improved log-log estimate](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261027-e324b6).
  Antipov's [Rule30WhiteRunLogMargin](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-72d811) gives 6/5
  times log₂ a, then PR 504 gives 28/5. The same kit already implies
  L+87,864 ≤ a for the seed at a ≥ 177,578. Apply
  white_run_bound_single_pair at 87,866 using seed_white_black_176968
  and seed_D87868_early on two dates. Credit the [single-pair
  obstruction](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261103-462dc9).
  That result uses a white and a black two sites apart. It does not
  require a whole period. Our input is any adjacent periodic pair,
  independent of its colours. Adding another fixed wheel or replacing
  a gap certificate would fail the chain test. The horizontal lemma,
  transfer for all k,p and depth-independent extra wait are the case
  for S57. The uniform bound illustrates them.
* [Dyer et al.](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-19e94d)
  give L ≤ m+2 in every column after arrival. We use monotonicity
  of the eastern neighbour during a white run and the kit's preRow_step
  directly. [Villafuerte](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261028-e34744)
  includes conditional diagonal estimates. Rule30VacuumGapAncestry
  (bair82) already rewinds white pairs to black ancestors and
  transfers to periodic templates under ancestry budgets. Our
  bounded rewind uses the starting pair, then carries that clock
  across both regions. Rule30EdgeLocation (Cappallo) locates a
  periodic endpoint and bounds repeated masked words. Here the
  stripe supplies the periodic endpoints needed to apply locate.
  [Herbert's settled-band repeat](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261022-1d5070)
  and our S56 concern repeated joint observations. The white run in
  the conclusion here is of a single physical column.
* [Benboubakeur et al.](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-7b1cac)
  already obtain settling by 152·2^⌊w/23⌋ for the white-wall half-line
  using a front walk. Lowry gives the reset, Herbert and collaborators
  give four fronts, monotone agreement, recurrent clocks and the first
  loss, Quint and Gemini give the gap bounds and pairedGapExclude.
  The two parameter choices at gaps 24 and 26 belong to Antipov.
  We recheck them by kernel reduction. No claim to these certificates
  or to the idea of using gaps to advance settlement.
* Open PRs at the check, including changed files and discussion.
  PR 504 e7f4541c082e and [502](https://github.com/WolframInstitute/Rule30PrizeKit/pull/502)
  3a90071219e2 (one marked interruption) are closest. The others are
  784 616f5fddd7e6 (degree two), 785 3753b2242695 (Walsh),
  786 818292474c6b (automaticity), 789 80465b12c62d (cone),
  797 26065f11575f and 798 21d9d46a310c (factors). No matching pair
  theorem found. Outside searches on Rule 30, white runs, left
  diagonals, settling time and clock bounds led back to the prize
  material and general background. No external priority claim.

## What to review and keep

1. Check the onset and indices at the join, especially z=k, p=1,
   the last possible white predecessor and the two freely chosen bits.
   Check the gain g including a loss immediately after k.
2. Try to reduce the quadratic wait. The proof allocates p ticks per
   site in a string with many nearby black occurrences. Can their known
   dates force many resets within the same period? An age linear in p
   would change the logarithmic coefficient. A second worthwhile test
   is whether a single marked interruption can use the same transfer
   without duplicating PR 502. Do not hold the pair theorem for a new
   finite wheel record.
3. For the kit, retain the horizontal obstruction, dated pair, finite
   return and reverse test. The clock bridge and general column result
   have a separate dependency chain until run_at and can be split at
   that point. The dependency pass on every_column, seed_log and
   forced_disagreement left only two generated equation names outside.
   Compare PRs 502/504 again before assembly. Their maintainer wants a
   single shared home for the adapted Dyer helpers. This proof imports
   neither port. Reuse an upstream gap28 if available, otherwise give
   Antipov explicit README and PR credit. Keep IDs and provenance in
   the credits, outside the kit module docstring. Keep measured returns,
   large example tables and the [separate jump classification](../jumps/README.md)
   outside the patch.
4. Verify the portal import surface at assembly. The artifact here uses
   kit imports and names, not a packaged Rule30Submission module.
   The nine candidate headlines belong to the fifteen checked ones.
   No entry or PR has been sent.

## Replay

With Lean 4.35.0 and the seven imported modules built at the revision
above, from this directory run

    shasum -a 256 -c SHA256SUMS
    bash verify.sh /path/to/Rule30PrizeKit /path/to/empty-scratch
    python3 -B observed.py

The [verifier script](verify.sh) checks warnings as errors, leanchecker
and the kit's Check.lean on a partial claim. All 15 passed, 276 constants,
no new axioms. The [seed comparisons](observed.py) were also rerun
with matching output. The unconditional theorems do not use them.
