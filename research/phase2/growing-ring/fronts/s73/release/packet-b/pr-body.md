Adds `Rule30CheckerboardFronts` and `Rule30CheckerboardLockEntry`, with their imports and catalogue rows. The first module bounds the speed of every unlocked checkerboard front. The second relates the past of finite changes to the growth of mismatches at the front.

**`Rule30CheckerboardFronts`**

A row that is the checkerboard to the left has its front at the first even-anchored pair that is not white, black (`FrontAt`).
- `unlocked_front`: a front that is not locked stays so and moves at most `2 t + 4` cells in `t` ticks, whatever stands to its right.
- `two_speeds`: so a front is locked for ever, or it is locked for `s` ticks and then moves at most `2 t + 4` cells in any `t` ticks.
- `lock_of_cleared`: `2 t + 6` clean cells after `t` ticks show that the front was locked at the start.
- `attained`: one finite change is at `2 t + 4` at `t = 2, 6, 10, …, 42`.
- `beside_black`: the same bound to the right of a column, as long as the column stays black.

**`Rule30CheckerboardLockEntry`**

- `enters_iff_outruns`: the past of a finite change enters the lock exactly when, at some tick `t` back, it reaches more than `2 t + 4` cells to the left of the front.
- `growth_of_deadline`, `deadline_of_growth`, `exists_deadline`, `all_enter_iff`: every finite change enters the lock if and only if, for every `k`, a front that has been unlocked for long enough has more than `k` cells off the checkerboard in a bounded window. Both directions have the same least time for each `k`.
- `three_off`: for `k = 2`, with the 19 ticks of `Rule30CheckerboardPerturbationCones`.
- `no_return`: assuming every nonempty finite change enters, a row with checkerboard tails in equal or opposite phases can return to a translate of itself only if it is a pure checkerboard.

Whether every finite change enters the lock stays open.

**Next to what the kit has**
- `Rule30CheckerboardLock` has the locked fronts. `Rule30CheckerboardDynamics` shows that three moves of four cells in a row need a lock, which bounds the average of the others by 10/3.
- `Rule30WallPotential` bounds the speed from below.
- By `Rule30SuperluminalWaves.spatially_periodic` and `Rule30WallLocking.interface_wave_shift_eq_period` a row as in `no_return` could only move right by one cell a tick. `no_return` is about this case.

This pull request leaves Quint’s module unchanged. A separate shortening using `lock_of_cleared` at `t = 3` would preserve all five theorems and all four public definitions.

**Reused from the kit**
- `Rule30CheckerboardLock`: the lock, `lock_pre`, `lock_run`, `front_exact`, `pre_clean_left`, unique pasts.
- `Rule30CheckerboardPerturbationCones`: `flipList`, `evol_lock_of_screened_cluster` and the results for one and two cells.
- `Rule30TwoColumnNotRegular.evol_clean_right` and `Rule30ZeroBoundaryBarriers.evol_local`.

The finite part is three tables of at most `2 ^ 11` cases and the 42 ticks of `attained`, all by `decide +kernel`. On kit main `08b37fd`, both modules and their dependencies built successfully (24 jobs). `Check.lean` accepted all 14 theorems with the standard axioms only. `leanchecker` replayed both modules.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
