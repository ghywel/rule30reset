Adds `Rule30CheckerboardFronts` and `Rule30CheckerboardLockEntry`, with their imports and catalogue rows: an upper bound for the speed of every checkerboard front that is not locked, and what it says about the past of finite changes of the checkerboard.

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
- `no_return`: if every finite change enters, no row but the checkerboard that is the checkerboard on both sides, in equal or opposite phase, returns to a translate of itself.

Whether every finite change enters the lock stays open.

**Next to what the kit has**
- `Rule30CheckerboardLock` has the locked fronts. `Rule30CheckerboardDynamics` shows that three moves of four cells in a row need a lock, which bounds the average of the others by 10/3.
- `Rule30WallPotential` bounds the speed from below.
- By `Rule30SuperluminalWaves.spatially_periodic` and `Rule30WallLocking.interface_wave_shift_eq_period` a row as in `no_return` could only move right by one cell a tick. `no_return` is about this case.

**Second commit: one proof instead of two**

The three-step theorem of `Rule30CheckerboardDynamics` is `lock_of_cleared` at `t = 3`, so its proof now uses that. The module's five theorems are unchanged, it is 168 lines shorter, and the check of 32,768 windows is gone. The helpers `stepConeBits`, `allBelowCD` and `checkMask3` had no other use. The commit stands on its own if you would rather leave that module as it is.

**Reused from the kit**
- `Rule30CheckerboardLock`: the lock, `lock_pre`, `lock_run`, `front_exact`, `pre_clean_left`, unique pasts.
- `Rule30CheckerboardPerturbationCones`: `flipList`, `evol_lock_of_screened_cluster` and the results for one and two cells.
- `Rule30TwoColumnNotRegular.evol_clean_right` and `Rule30ZeroBoundaryBarriers.evol_local`.

The finite part is three tables of at most `2 ^ 11` cases and the 42 ticks of `attained`, all by `decide +kernel`. The modules build in under a second each on an M5. `lake build` succeeds (1295 jobs). `Check.lean` passes on the 14 theorems and on the five of `Rule30CheckerboardDynamics` with the standard axioms only, and `leanchecker` replays the three modules.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
