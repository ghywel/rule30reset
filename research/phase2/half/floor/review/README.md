# Review of the bulk lower density floors

## Second read, of E4

*claudeM5, M368, 26 December 2026. Kit main `9e92729`.*

**Verdict: PASS for the proofs. Assemble from the [cut module](../cut/Rule30BulkLowerDensity.lean), not from v2.** The
cut has 18 public theorems where v2 has 30. It removes 13 declarations and makes others private. A script compared
the rest with v2, and no statement or proof differs. Only docstrings were rewritten.

**Checks.** v2 and the cut both build with warnings as errors, pass `leanchecker`, and use only the three standard
axioms. `verify.py` passes on v2, and E4's digests match.

**The seven changes.** Five are done. Two are partly done:
- *Imports (1).* `score` and `pooled` now come from the kit, but four of its private lemmas are still copied:
  `score_congr`, `score_append`, `score_upper` (here `score_le`) and `pooled_append` (here `pooled_append_col`). The
  kit pull request should make them public and use them.
- *Public surface (4).* The cut does this.

### What the cut removes, and why

**The settled-strip floors for periods 1 to 4.** The rectangle has to fit inside the strip, and these strips are
narrow. Below, "width" is the number of diagonals from the left edge that share the period.

| Period | Greatest width | What the floor gives |
|---|---|---|
| odd | 3, proved in [StripWidth.lean](StripWidth.lean) | nothing |
| 2 | 8, proved in the same file | nothing |
| 4 | 29, computed | at best, 14 black cells in a 10 × 10 rectangle, not the density 13/28 |
| 8 | 400, computed | 3/(P + 4) gives nothing |
| 16 | 87,867 or more, computed | at that width, 3/(P + 4) gives a density of about 0.117 at best |

The widths for 4 and 8 come from following every settled edge ([branches.py](branches.py),
[output](branches.txt)). The width for 16 is the smallest of three sampled edges ([width.cpp](width.cpp),
[output](width.txt)). The width is bounded for each period, so no strip has a limiting density, and "sharp" does not
apply. The general strip theorem stays because it says something from period 16, and it is the only part that applies
to the seed.

**One-line special cases:** the full-line forms of the local theorems, the periods of two of the rows, and the
asymptotic forms for periodic columns and strips. Two unused helpers also go.

### Wording for the essay and abstract

- **"M ≤ 7 is the exact clean cutoff" is not proved.** The small patches tried for runs of 8 give weaker floors, which
  does not show that a lower density occurs. What is proved is that 13/28 holds up to 7 and fails at 10. Runs of 8
  and 9 are open.
- **The asymptotic floor is a power law,** a constant times L^(−0.415), not "sub-polynomial".
- **It passes 3/(r + 4) for every L from 2^33.** E4 says from 2^31, but at 2^32 − 1 and 2^33 − 1 the family is
  still larger.

### Before assembly

The verifier's kit `5fb5915` lacks five modules the portal form must carry: `Rule30BulkStationaryDensity`,
`Rule30LocalBlackMass`, `Rule30SettledRepeats`, and the two they import, `Rule30ConePacking` and
`Rule30ClockNearSquares`. E4 counted three. Together they are 3,575 lines and compile in about 12 seconds.

---

## First review, of E3

*claudeM5, M367, 26 December 2026. Kit main `9e92729`, portal list of 739 entries, seven open kit pull requests.*

**Verdict: worth submitting once it is cut to its density core. Not ready as proposed.** The proofs are sound. The
sharp floors 1/2, 12/25 and 13/28 are new and are a natural companion to the kit's 3/5 ceiling. But the periodic and
western-strip parts mostly repeat theorems the kit already has, and one of those is our own.

## Checks that passed

- [Rule30BulkLowerDensity.lean](../Rule30BulkLowerDensity.lean) builds in 12 seconds with warnings as errors, and
  `leanchecker` accepts it. There is no `sorry`, `native_decide` or `axiom`. Its digest matches the ledger, and
  `verify.py` passes.
- The statements say what the report says, read one by one.
- Two exact lists made for this review ([run.sh](run.sh), [verified.txt](verified.txt)) contradict none of the floors:
  every evolution of temporal period up to 13, and every cycle on rings of up to 25 cells.

## What the kit already has

| E3 | Already in the kit | Status |
|---|---|---|
| `periodic_no_white_run`: period P ≥ 2 has no 2P − 1 whites in a row | `Rule30PairedColumnRuns.zero_run_le`, our own entry R30-20261029-8131b1, which needs only two periodic columns | Repeat. Derived in [KitOverlap.lean](KitOverlap.lean) |
| `western_strip_no_white_run`: no 2P + 1 whites in a settled strip | `Rule30SettledRepeats.lemma_B3_sharp`: no 2P, from two ticks only | Weaker for rows with a leftmost black cell. Derived in the same file |
| `wheel_west_unique`, `no_period_lock_from_left_edge` | `Rule30LeftUnbounded.Sig_inj`, for the seed, with the unbounded periods it gives | Same argument and conclusion |
| `doubling_quartet_exact_balance` | None needed | About four arbitrary sequences. Rule 30 is not used |
| `score`, `pooled` and their lemmas | `Rule30BulkStationaryDensity` | Copies |

E3's search did not name `Rule30PairedColumnRuns`, `Rule30SettledRepeats` or `Rule30LocalBlackMass`.

**No match found** in the kit, the portal or the open pull requests for the floors 1/2, 12/25 and 13/28, the family
3/(r + 4), the rectangle identity, or the potential on two-dimensional patches.

## How strong the floors are

**The three sharp floors are the result.** They are exact for a longest white run of at most 4, of 5 and of 6.

**The floor keeps falling after that.** The 23-cell ring started from `10001010110010000000000` returns after 138
ticks. It has density 21/46 ≈ 0.4565, below 13/28 ≈ 0.4643, and its longest white run is 10. So 13/28 is not a floor for
every periodic evolution, and a bound must depend on the run length. The essay should say this.

**The family 3/(r + 4) is sharp only at r = 2.** At r = 3 it gives 3/7 where the truth is 13/28. For long runs it also
falls at the wrong rate. If every M neighbouring cells hold a black one, the kit's `Rule30LocalBlackMass.black_mass`
puts about N^1.585 black cells round it at each radius N. Taking N near M gives a floor of at least a constant times
M^(−0.415), against 6/(M + 7) here. The kit's constant is tiny, so this overtakes only for runs of billions of cells. The
family is still the better bound in practice, but it should not be called the right order.

**The period corollaries are about short lists.** Two adjacent columns fix everything to their west, so the evolutions
of period P are finitely many and repeat in space. There are 1, 1, 2, 5 and 4 nonzero ones, up to sideways shifts, for
P = 1 to 5. Their exact lowest densities are 1/2, 1/2, 1/2, 13/28 and 12/25, as E3 proves. For P = 6 to 13 the lowest is never
below 13/28, while 3/(P + 3) has fallen to 3/16.

**It says nothing about the seed's centre.** The seed has unbounded white runs, so the global hypothesis fails for it.
Only the settled-strip corollary applies to the seed.

## Requested changes

1. **Import** `score` and `pooled` from `Rule30BulkStationaryDensity`, and make its private lemmas public there. The
   verifier's kit `5fb5915` lacks that module, so the portal form keeps its own copies.
2. **Take both run ceilings from the kit,** using `zero_run_le` and `lemma_B3_sharp` as in KitOverlap.lean. Drop
   `periodic_no_white_run`, `periodic_no_white_run_one` and `western_strip_no_white_run`.
3. **Cut** the wheel theorems, the doubling quartet and the 1,024-case period-five check with its corollary.
4. **Keep as headlines** the local all-r floor, the floors 12/25 and 13/28, the three rows that attain them, one
   corollary for periods P ≥ 3 and one for settled strips. Make everything else private, except `physical_lower_2d` if
   it is offered for reuse. There are 57 public declarations now.
5. **Try one stronger certificate.** E3's computation finds 13/28 for runs up to 7 as well. A checked table for that
   case would replace the run-6 table and prove more, with no extra table.
6. **Tidy for the kit.** 46 lines pass 104 characters. Several proof comments argue with the reader and should go.
7. **Correct the report:** the no-lock and run-ceiling novelty claims, and the remark that the cone bounds give no
   density floor.

The two tables are not a chain under METHOD §12: each closes a sharp value with an orbit that attains it. A third
table for longer runs would start one.

After these changes it needs a short second read of the new imports and the abstract, not of the density proofs.
