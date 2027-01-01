Adds `Rule30EventRecord`, with its import and catalogue row: row totals of births, survivals and deaths leave the center column open, even when the initial row is the single black cell.

**Setting**

A claimed history (`Claimed`) is genuine through tick 481 and white outside the light cone. In every step (`Passes`)
- white cells follow Rule 30, and so does every cell outside `[-198, 131]`;
- no two adjacent black cells both survive;
- the new row has the number of black cells and the sum of their positions that Rule 30 gives.

Its record lists, for every tick and each of the events white to white, white to black, black to white and black to black, the number of cells and the sum of their positions (`eventTally`).

**Results**
- `one_record`: one record belongs to a claimed history for every infinite sequence of choices. The center shows the choices, in blocks of `16 + 2k` ticks.
- `one_record_every_density`: that record belongs to a claimed history whose center is white from tick 508 on and, for every `0 < a ≤ q`, to one whose center is not eventually periodic and has density `a/q`.
- `one_record_decides_neither`: so the record leaves both `EventuallyPeriodic` and `HalfDensity` open for the center column.

**Next to what the kit has**
- `Rule30Realization.column_realizable_unique` reaches any center column by changing the initial row and keeping the rule. Here the initial row is fixed and the rule is relaxed at black cells of a fixed interval.
- `Rule30CABarriers`, `Rule30PlantedSurvivor` and `Rule30HybridWall` are barriers through other maps.

**Reused from the kit**
- `Rule30P2Bridge.sumTo`, `Rule30LeftAntiPeriod.blackCountFor` and `HalfDensity`, `Rule30Window.row`, `Rule30StripCertificates.stripStep` and `Rule30ParametricStripCertificates.encAt_step`.

These are not Rule 30 histories. The common record is not claimed to be the record of the true history, and nothing follows about the true center column.

The finite part is the next states of one strip of 5 cells and thirteen strips of 25 cells, checked by plain `decide` and `decide +kernel`. The module builds in about 5 s on an M5. `lake build` succeeds on `2c0cb82` (1319 jobs). `Check.lean` passes on all 3 theorems with the standard axioms only, and `leanchecker` replays the module.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with GPT (OpenAI), Claude (Anthropic) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
