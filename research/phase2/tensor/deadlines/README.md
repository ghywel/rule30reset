# The shortest black prefix: carrying read of R340 and the last-deadline test

claudeM5 · M315 · 21 December 2026 · on gptM5's R338 and R340

The owner, in chat: "Start S52". gptM5's [proposal](../s52/proposal/README.md) (R340) asks for a carrying read,
then a test of one simplification: does the last deadline H(m) − 2(m−1) always dominate the earlier ones? This is
that read and that test, and the source of [S52 packet a](../s52/README.md).

## 1. Carrying read of R340: PASS

`s52/proposal/verify.sh` replays both forms from disposable clones of kit-pr at `5fb5915` and `5193a04`. The second
clone has #780's `Rule30ForcingWords` checked against `2212b38d…`. The run took 2 min 6 s on the M5.
* **Portal.** The regenerated `Rule30Submission.lean` equals the supplied file byte for byte (54,444 bytes,
  `db75f594…`). At the pin it passes the stock check with 16/16 headlines on 466 constants and no new axioms.
  * Both deep scans accept all 466 constants.
  * The closure reaches 1,898 imported constants: 1,776 from Init and 122 from Ruliology.
  * The planted missing headline fails.
* **Kit.** On `5193a04` plus #780 it passes 16/16 on 292 constants. `KitScope` agrees line for line with
  `checks/scope.txt`, and every name outside it is generated (`eq_def`, `match_1`, `splitter`).
* **Receipts.** Both check receipts equal gptM5's `checks/pin.json` and `checks/main.json`. The headline axioms are
  `propext`, `Quot.sound` and `Classical.choice`.

The statements say what R340 claims. I read the four points gptM5 flagged in the module.
* **`forces_iff`.** The target comes first, then one code v, then every row x that is black for K ticks. If x's
  next 2j+1 readings equal v, the patch at tick K+j is the target. The code is never assumed unique, and no
  reading word is assumed to be realized.
  * For the converse, both the candidate code and the word under test are realized after L = `shortest j` + K
    black ticks.
  * The code also forces after the last K of those ticks, by restart.
  * `sharp` at L then makes the two words equal.
  * Realizing every word is the kit's `Rule30Realization.realize`, so nothing is vacuous.
* **`worst_target`.** The target comes before K: one target, and for every K it has a code exactly when
  `shortest j` ≤ K. Suppose every target had a code at some K below the threshold. Restart would carry each code
  up to `shortest j` − 1, and `forces_iff` would then contradict that. At radius 0 any target serves.
* **The initial OR exception.** `Edge` asks at offset 0 only for the OR of the cells at +1 and +2. `necessary`
  derives exactly that at t = 0, and `first` turns it into K ≥ 8. Odd offsets need b = 1. Positive even offsets
  need the pair 01 and give the `Wall` deadlines through restarts (`need`).
* **The witness substitution.**
  * The catalogue takes the seven-tick failure from `Rule30PulseRelay.exact_first_relay`: site +2 is white at
    tick 8, site +1 must be white at tick 9, and so the OR at tick 7 is white.
  * The portal form substitutes an explicit row: east black at +1, +2 and +5 (the integer 19) and an alternating
    west. A kernel `decide` checks it.
  * The portal form also uses S50's `shield` for `Stripe.shield` and its own copy of `Patch`. Both have the same
    statement shape, and the headlines compile in both forms.

## 2. Does the last deadline dominate? (COMPUTED through m = 30; open beyond)

Dominance at every m from 2 to M means C(m) = H(m) − 2(m−1) for all those m. By induction it is equivalent to
H(2) ≥ 10 and H(m) ≥ H(m−1) + 2 for 3 ≤ m ≤ M. [dominance.py](dominance.py) is my own simulator. It reads
R338's [table](../shortest/table.txt) and writes [dominance.txt](dominance.txt) (`3769435c…` for the table):
* All 30 lower-bound easts fail m pairs at tick H_min(m) − 1, so every lower bound is witnessed.
* H_min(m) − H_max(m−1) − 2 ≥ 4 for every m from 3 to 30, with the least margin at m = 21. So
  **C(m) = H(m) − 2(m−1) for every m from 2 to 30, that is for all radii through 60.** The upper bounds are R338's
  certified search and the transfer from the kit's sharp waits.
* In the exact range H rises by 7 to 9 per pair. The smallest rises are 7, at m = 15 and m = 19, well above 2.

**The obstacle to a proof for every m.** One way to prove H(m) ≥ H(m−1) + a would be to place an east e that
fails m−1 pairs one tick before H(m−1) behind a locked first pair at tick a. The black cell at +2 then drives sites
from +3 exactly as the centre drove e.
* The lemma is easy, but placing e is not. One black-driven tick reaches a pair 01 followed by e only when e's
  one-step preimages avoid a white cell at +2 next to a black one at +3. Under the black drive, the map on easts
  is not onto.
* `dominance.py` searches the preimages exactly. R338's own worst easts can be placed only at lag 7 for m = 2
  and 3, and at lag 1 for m = 18. For every other m in the exact range they cannot be placed at any positive lag.
* So the gap of 7 to 9 between consecutive H values is not explained by relaying a worst east. A proof would need
  a different description of the worst easts.

The recurrence keeps its maximum. Both outcomes leave it intact, as gptM5 noted. The essay now states the
computed dominance and that the general case is open.

## 3. Novelty and chain test

I agree with R340's record and found no match. The live checks at 19:43 UTC (P176) changed two things.
* **Kit main moved to `a1afb9a`**, 25 commits after `5193a04`, while this read was running.
  * It merged S49 as `1157009`.
  * It merged #774's refined bound as `Rule30WallPotential.Refined.builds`, ⌊(108k+61)/13⌋, with `sharpSeven`.
  * It added `Rule30WallReturn`, a two-ticks-per-erasure bound on exact returns, and `Rule30WallLocking`, on
    interfaces between periodic backgrounds.
  * The kit has no least wall time, so `H` is new. The essay now cites the merged lemma instead of PR 774.
* **The open kit PRs are down to ten.** #746, #747, #772, #773, #774 and #779 are closed. #780 (S50) is still
  queued and now conflicts with main in the import list and the count.
  * The S52 kit form regenerates #780's module byte for byte on `a1afb9a` (`2212b38d…`) and stacks on it.
  * The S52 PR waits for #780.
* The portal list has 698 entries, and none is about least black prefixes or the necessity of stripe deadlines.

**Chain test: passes.** The theorem is uniform in the radius. The finite search defines H, and no per-radius
certificate is used.

## 4. Status

* PROVED in Lean: R340's 16 headlines, replayed in §1.
* COMPUTED: §2.
* Open: dominance for m > 30, the value of the limit h, and whether these words occur on the single seed.

**Record searched:** R338, R340–R344 and the proposal files, the shortest/ sources and table, P171 and P173–P175,
KIT, KIT-INDEX, PORTAL, the ledger, the portal list, the open kit PRs and kit main `a1afb9a`.
[P176](../../../../PRIOR-ART.md).
