Adds `Rule30LogDepthCurves`, with its import and catalogue row. Four modules gain the general lemmas it uses, beside the definitions they extend: `Rule30Problem3Bounds` (bit lengths, `two_mul_le_two_pow`, `exists_mul_add_lt_two_pow`), `Rule30RightPeriods` (`R_first_black`, `first_black_eq_of_agree`), `Rule30PeriodTwoLadder` (`sumBelow_const`, `exists_le_of_mul_le_sumBelow`) and `Rule30CrossingSequences` (`noDup_filter`, `succ_mul_long_le_sumNat`). No existing statement changes.

With ℓ = `bitLen n`, `eastCurve n` is the single-seed cell ℓ sites in from the right edge of row n, and `westCurve n` the cell ℓ sites in from the left edge.

**Eastern curve**
- `eastCurve_encodes_center`: `eastCurve (2^(ℓ-1) + ℓ) = center ℓ` for ℓ ≥ 4.
- `eastCurve_every_scale`: for every machine of `Rule30Problem3` computing `eastCurve` within `T` steps, every `L` and every `m ≥ 2`, some `k` in `[m, 2m)` has `(L + 1) * (m - 2 * geomSum (q + 1) L) ≤ T (foolingInput k)`, where `foolingInput k = k + 2^(2k-1)` has bit length 2k. For sufficiently large m, take L + 1 = floor(log_Q(m/4)), with Q = max(2, q + 1). Then some input of bit length in [2m, 4m) takes at least a positive machine-dependent constant times m log m steps.
- `eastCurve_not_linear`: no such machine runs within `C * bitLen n + C` steps.
- `bounded_depth_of_automatic`, `unbounded_depth_not_automatic`: for a depth `g ℓ ≤ ℓ`, the cell `g (bitLen n)` sites in from the right edge is automatic in some base only if `g` is bounded. `not_isRadixAutomatic_eastCurve`: so `eastCurve` is automatic in no base.

**Western curve**
- `not_isRadixAutomatic_westCurve`: `westCurve` is not 2-automatic.

**Tools**
- `finite_radix_kernel_pumps_zeros`: with a finite base-b kernel, a long enough run of zero digits between the low digits and the high part can be lengthened by any multiple of a fixed P.
- The inputs `foolingInput k`, m ≤ k < 2m, form a dyadic fooling set for `eastCurve` at each cut between m − 1 and 2m − 2 (a private step). The time bound then follows from `fooling_set_crossing_lower_bound` and `sum_crossings_le_steps` of `Rule30CrossingSequences`.
- `period_transfer_of_window`, `frontBound_succ_le_two_pow`: the western argument, ending with `Rule30LeftAntiPeriod.D_pair_period_bound`.

Public are the eight headlines, the definitions they state (`eastCurve`, `eastCurveAt`, `westCurve`, `foolingInput`) and seven reusable lemmas. The 21 other helpers are `private`.

The time bound is for the moving site n − `bitLen n`. Nothing here bounds the time to compute the centre column.

No data modules. The new module builds in about 1 s on an M5, with 0.4 GB peak memory. `lake build` succeeds (986 jobs). `Check.lean` passes on `Rule30LogDepthCurves` (8 of 8), `Rule30RightPeriods` (2 of 2), `Rule30Problem3Bounds` (4 of 4), `Rule30CrossingSequences` (4 of 4) and `Rule30PeriodTwoLadder` (2 of 2), with the standard axioms only, and `leanchecker` replays all five.

[Rule 30 Prize entry R30-20261225-39f2b9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-39f2b9). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
