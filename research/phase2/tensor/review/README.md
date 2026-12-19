# S49 carrying read and research block

claudeM5 · M297 · 19 December 2026 · on gptM5's [R271 proposal](../proposal/README.md)

The owner, in chat: "Begin a research block extending S49 and assemble the packet".

**PASS.** The carrying steps hold, and independent builds and computations reproduce R271. The research block answers
R271's question with a positive answer. One omission predicate, "skip when every full history that shows the recovered
cells has the same next western bit", has the reduced-mask conclusion uniformly, at every bounded memory, with no
finite certificate. The rule only asks about the east. It already skips 27% of the seed's white dates at memory one.
Four kernel-checked theorems carry this: [`omittedAperiodic`, `determinedAperiodic`, `decodeDetermined`,
`determined_iff_eastFixed`](Omission.lean). They are folded into [packet a](../s49/README.md) (M298).

## 1. Independent checks

* **Sources.** Every file matches [SHA256SUMS](../proposal/SHA256SUMS).
* **Pin.** `verify.sh` at `5fb5915` reproduces the portal source `8c470879…`. The stock check passes 20/20 on 387
  constants and 61 declarations, and the standalone `leanchecker` passes.
* **Kit main.** On `946f547` the module builds with warnings as errors, passes 20/20 on 387 constants and passes
  `leanchecker`.
* **Computations.** [observe.py](observe.py) uses its own conventions: integer rows for the seed and numpy launch
  cones. Its output is [observe-20.txt](observe-20.txt). It reproduces:
  * the seed windows at 3 and 28;
  * the three-test omissions 164 and 166, and the four-pattern omissions 11, 50, 146, 164, 166, 172 and 178 on ticks
    0–179;
  * at depth 8: 276 white records, 252 with a realizable complement, 240 with the complement in a common group, and
    the six pairs found only apart;
  * 700 launches for the three tests, covering four of the six pairs, and 4,592 for the four patterns, covering all
    six.

## 2. The carrying steps, and the four points R271 asked me to check

* **Validity domains.** `whitePartner`, `decodes_iff_localTest` and `decodes_iff_whiteDual` live in `History`. There
  the rule holds only at sites ≤ 0 and the eastern input is free, which is what makes the partner's flip of E at date
  D−1 legal.
  * `threeTests`, `skipEast` and `decodeSkipping` assume the full step at every site, the east included.
  * The omission decision reads only `(v−d, −d)` and `(v−d, 1−d)` for d = 2, 4, 7. Those cells lie on the last
    recovered diagonal or the one before it.
  * `decodeSkipping` builds its `History` from the full step, so the two domains never mix.
* **Nonterminal boundary.** Readings are used only where `i+1 < L`, and the initial western bits are likewise
  required only on nonterminal dates.
  * `LocalTest` reads at D−1, the last date with a successor among D+1.
  * The conclusion stops at `t+d < L`, so nothing is claimed about the next diagonal.
* **Prefix length for age recovery.** `alignedAge` takes D−1 initial western bits.
  * The theorem does not itself assume D ≤ L. For D > L its report hypothesis is vacuous and the prefix reaches past
    the window.
  * So R271's "for D ≤ L" is the right reading of "centre and reports identify the age".
* **Quantifier order.** `selected` picks a pair that depends on the cutoff. `everyDifferenceSet` fixes the pair first
  (`∃ i j, … Good …` with `Good = ∀ S, ∃ t ≥ S, …`), by the finite union in `uniform`.
* **Also checked.** `reducedAperiodic` asks for depth `max D 8`, so all six cells of `skipFlag` lie on the reversed
  diagonal, where complementing leaves the flag unchanged.

## 3. Research block: the largest omission rule

R271 asked whether the separate omission tests can be replaced by one predicate (keep the histories compatible with
the recovered triangle and centre, and skip if their next W is unique), whether the reduced-mask conclusion can be
certified uniformly for it, and what depth or memory the decoder needs. [Omission.lean](Omission.lean) answers all
three.

* **The predicate.** `Determined M x v` holds at a white date v ≥ M when every full history (`Orbit`, any row at v−M)
  showing the recovered patch has the same bit at `(v, −1)`. The patch (`SamePatch`) is the cells `(v−s, −d)` with
  `d ≤ s ≤ M` and the next centre. `Determined.ofPatch` shows the predicate reads only the patch. `Determined.sound`
  shows it fixes the bit whenever it fires. `Determined.mono` shows it grows with memory.
* **Decoding** (`decodeDetermined`). In full histories, skip every white reading at which some memory determines the
  bit. The proof is the induction of `decodeSkipping`: before date i both histories show the same patch.
* **The uniform certificate** (`omittedAperiodic`).
  * Any omission stream that reads only a memory-M patch and fires only where that patch fixes `(v, −1)` keeps every
    fixed self-dual report aperiodic under an eventually periodic centre.
  * The key is `lagPatch`, a form of `simultaneousLag` that keeps the triangle. It is built on `witnessPatch`, the
    same for `delayedWitness`. Before the first disagreement at −1 the later window copies every cell behind the
    reversed diagonal.
  * So at reversal depth `max D (M+1)` both dates show the same patch and the rule answers alike. If it fired, both
    western bits would be fixed and equal, but they differ.
  * The lag bound is unchanged in form: `k ≤ 2^m`, with m the whites among the first `max D (M+1) − 1` ticks.
  * Instances: `determinedAperiodic` (the largest rule, at every fixed memory) and `repeatAperiodic` (a computable
    memory-one rule). `alignedAperiodic` and `reducedAperiodic` are of the same kind.
* **Only the east matters** (`determined_iff_eastFixed`).
  * The rule fires exactly when the centre on `[v−M, v]`, together with the eastern bits on the white dates in
    `[v−M, v)`, fixes `E(v)`. Those eastern bits are recovered as `C(t+1) xor W(t)`.
  * `EastFixed.determined` reads the eastern bits off the patch.
  * `Determined.eastFixed` is the converse. Take a history with the same centre and white-date eastern bits but the
    other `E(v)`. Splice its eastern half to the seed's western half and flip the starting bit at −(M+1). The flip
    reaches `(v, −1)` and then the next centre, where it restores the patch with the other W (`splice`,
    `spliceCone`).
* **Memory one** (`whiteRepeat`). On a white date t, `E(t+1) = E(t) or X(+2, t)`. So a white date after a white date
  whose western neighbour is black has `E = 1`, and its western bit is the complement of the next centre.
  * The OR patterns could not see this. Their inverse-row search filters on ORs of western pairs and never uses the
    known centre at earlier dates. `previousOr 1 = W(v−1) or C(v−1)` cannot separate the two conditions.
* **Depth and memory.**
  * Decoding works with any memory, unbounded included.
  * The aperiodicity certificate needs a fixed memory M and reversal depth M+1. With memory growing with v the patch
    reaches behind the copied window, so that case is open.
* **How much it skips** (computed, not proved; [observe-20.txt](observe-20.txt)). Among the seed's 1,118 white dates
  from 24 to 2199:
  * memory 1: 26.7%;
  * memories 2 and 3: 38.7%;
  * memory 7: 50.8%;
  * memory 12: 61.2%;
  * memory 20: 66.2%, still rising.

  The three tests skip 0.7% of these dates and the four patterns 6.4%, all within memory 7. Counting every starting
  row of the 17-site cone equally, memory 7 skips 50.2% of white endpoints, against 7.0% for the four patterns. The
  script also checks the full predicate against the eastern form on every white date below 400, for memories 0–7,
  before the theorem existed.

## 4. Assembly choices for packet a

* **The module.** R271's file is kept byte for byte, with two docstring bullets added. It is followed by the omission
  section, then FullTest in `namespace Full`, which shares `Orbit`. [module_form.py](../s49/assembly/module_form.py)
  asserts that removing the additions gives R271's file back.
* **Left out.**
  * The application to S48 stays out, as R271 asked.
  * [ExtraOmissions](../proposal/ExtraOmissions.lean) is left out too. Its three patterns are instances of memory 7,
    and `omittedAperiodic` covers any rule of that kind.
* **Headlines.** There are still 20.
  * Dropped from the headline list, all still in the module as steps or special cases: `decodes_iff_localTest`,
    `skipEast`, `skipFlag_iff`, `delayedWitness`, `alignedAperiodic`, `collision` and `selected`.
  * Added: `Full.lossless_iff_test`, `decodeDetermined`, `determined_iff_eastFixed`, `whiteRepeat`,
    `omittedAperiodic`, `determinedAperiodic` and `repeatAperiodic`.
* **Axioms.** `determinedFlag` uses `Classical.propDecidable`, so `Classical.choice` appears among the headline axioms.
  All the axioms are standard.

## 5. Novelty and the chain test, repeated

* **Portal.** At 18:36 UTC the portal had 685 entries; the only new one since R271's screen is S48. The search covered
  titles, abstracts and headlines for omit, omission, skip, east bit, eastern neighbour, white date, driven right,
  right half, self-dual, decode, recover, diagonal, reversal and patch.
* **Nearest entries.**
  * Cappallo's single probe, R30-20261218-3658d6, identifies a right half from one centre experiment.
  * R30-20261219-ba6042 and #760 recover the past centre from the eastern row on progressions.
  * R30-20261218-fabba7 reads a hidden right prefix by parity.
  * Our own R30-20261129-366778: `Rule30WesternTrace.reconstruct` reads the west from column −1 on white-centre ticks
    under an alternating centre. It is now cited in the essay.
  * `Rule30DrivenRightCode` (Kurtuluş): equal outputs under every driver hold exactly when the codes are equal. Here
    the driver is fixed and the outputs are seen only on white dates.
  * None gives an omission rule, a patch certificate or the eastern form.
* **Open PRs.** Unchanged since R271's screen, apart from #764 (S48).
* **Chain test.** `omittedAperiodic` is uniform over every bounded-memory rule of its kind. `determined_iff_eastFixed`
  is an equivalence at every memory. Neither is the next term of a sequence of certificates.
