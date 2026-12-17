This adds one catalogue module, `Rule30WesternReferences`. Read the single seed's west outwards from site −1. Lowry's marks are first departures from the all-white western word that arrive at a black centre. Here any fixed western word serves, white arrivals count exactly when a local test passes, and the seed has one recurring reference in every residue class of ages. An alternating west writes the next centre readings whatever the east, with an exact period in its length, and four western shapes at arbitrarily late ages would exclude an eventually alternating centre.

**The frame.** Depth `j` is site `−(j+1)`. A row departs from a fixed infinite word `R` at depth `d` when its first `d` western cells agree with `R` and the next differs. The difference moves one site east per tick, reaches site −1 at tick `d` and can change the centre at tick `d+1`.

**Any reference** (`SeedFamilies.problem1_of_black`, `SeedFamilies.problem1_of_visible`, `SeedFamilies.problem1_of_batches`). For any `R`, departures at unbounded depths that arrive at a black centre give Problem 1, as do departures at white arrivals that pass the local test. Finite batches of ages split pairwise at visible first differences need no common reference. A period `P` from `T` leaves at most `T + P` centre futures (`Families.batch_bound`).

**Visibility** (`Visibility.visible_iff`, `Visibility.forever`, `Visibility.stripe_visible`). The test computes the earlier gates from the western prefix and the centre, and asks whether every eastern half giving those gates has the same gate at the arrival. It is exact among all rows. When it fails, an unrestricted row with the same entire centre column departs at the same depth; its west is recovered column by column as in `Rule30Realization.column_realizable_unique`, here with a prescribed first difference. Departures from the alternating word arrive white and are visible from depth 9.

**Recurrence on the seed** (`Recurrent.recurrent_residue`, `SeedLimits.recurring_siblings`, `Recurrent.small_iff_tail_period`).
- For a radius-one rule that may vary by site, with a free boundary, a finite list covers all late prefixes exactly when one period holds at every sufficiently deep site. With Jen's theorem the seed's west has no finite cover, in any sample of ages with bounded waits.
- So in every residue class of ages one reference has departures at unbounded depths, each recurring after every age cutoff with one arrival colour, and each departing limit word can be followed to every width.
- Under an eventual period these splits are hidden, at white arrivals with opposite eastern neighbours, and one arrival phase hides splits at every depth (`SeedFamilies.hidden_in_every_phase`, `SeedLimits.one_arrival_phase`).

**The alternating code** (`Stripe.read_next`, `Stripe.prescribe`, `Stripe.read_visible`, `Stripe.three_bits`, `Stripe.code_repeats`). After `K ≥ 7m+2` alternating western cells, black first, the next `h < 4m` western cells and the centre readings at ticks `K+1` to `K+h` determine each other, whatever the starting centre and east. At `K = 9` the readings at ticks 10 to 12 are `a`, `a = b` and `a ≠ c`.

**Its exact period** (`CodeClock.least_period`, `CodeClock.half_rate`, `CodeClock.lower`). The code repeats in `K` exactly at the common periods of the odd right-edge words of width `h+2` under the OR clock of `Rule30GateClocks`. So the least period is the largest of their periods, at most `2^(1 + u + Q(1, u))` with `u = ⌊h/2⌋`, and every positive period `p` has `2p > h+2`. For `h` from 1 to 7 the least periods are 2, 4, 8, 8, 16, 32 and 32 (`CodeClock.short_periods`).

**Period two** (`SeedBudget.no_alternation`). If the centre alternates from a black tick `T`, no four rows aged at least `T + 70` depart from one reference at depths `d`, `d+2` and `d+4` and match it through length `d+5`, for any `d ≥ 14`. The proof uses `Rule30UniformEntry` and the gap pairs of `Rule30AlternatingArrivals`.

**Scope.** Unbounded visible depths along one reference, a black arrival colour along the recurrent reference and four-row groups beyond every cutoff remain open on the seed. All three prize problems remain open.

**Layout.** The module carries the portal proof under `Ruliology.CellularAutomata.Rule30WesternReferences`, twenty sections in the portal's order.
- The portal source carries `Rule30UniformEntry` and its four dependencies, which are newer than the verifier's revision. Here they are imported, with `Rule30GateClocks`, `Rule30Jen` and `Rule30Prize`.
- The portal's internal namespace prefix `SplitForecast` is dropped, so `Rule30Submission.SplitForecast.Visibility.visible_iff` is `Rule30WesternReferences.Visibility.visible_iff` here.
- The two selective opens of `Rule30GateClocks` name the namespace in full. Inside `Ruliology.CellularAutomata` the short name also resolves through the enclosing namespace, and the opened names would count as ambiguous.
- `CodeClock.phase` is public here, because the module system exports the body of `CodeClock.edge`. The [script that writes this module](https://github.com/ghywel/rule30reset/blob/main/research/phase2/representation/s47/assembly/kit/kit_form.py) is in the rule30reset record.

**Checks.** Core Lean 4.35.0 at `ba41cd1`.
- **Build.** The module builds, and the whole catalogue builds with it (`lake build Ruliology`, 817 jobs). Compiled alone it takes 6.0 s and 1.9 GB on an M5 laptop, with no warning.
- **Stock partial check.** `Rule30WesternReferences` passes with its twenty headlines, standard axioms only, 1,192 constants. A planted absent headline fails. The standalone `leanchecker` passes.
- **Portal.** The portal source, with the five carried modules, passes the stock check at the verifier's revision: 1,948 constants, 20 of 20 headlines, standard axioms only.
- **Catalogue.** The module files go from 813 to 814, and `Rule30PrizeKit.lean` gives the new count. The row ends the table *Added in the kit*.

**Portal entry.** [{PORTAL_ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{PORTAL_ID}).

**Credit.** Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Other work used.** The kit's `Rule30Jen`, `Rule30Prize`, `Rule30GateClocks` with `Rule30RecordCharge`, and `Rule30UniformEntry` with `Rule30AlternatingArrivals`.
- **Closest earlier results.**
  - Lowry's `Rule30MarkedGaps` is the case of the all-white reference with a black arrival.
  - Kurtuluş's `Rule30LateForks` gives late forks with quantitative witnesses, the input of an earlier proof of the recurrence. Kopra's Theorems 4.6 and 4.7, formalised for right halves in `Rule30Equivalents.LimitPoints`, have the window argument and the use of Jen. Here the period is common to every deep site, the converse holds and the rule may vary by site.
  - The stripe's first defect is in `Rule30ZeroBoundaryStripe`, and the black shield and eastern readout in `Rule30BlackRuns`, `Rule30FiniteBlackRuns` and Cappallo's `Rule30StripeWall`, with `Rule30NineBlackWall` and `Rule30SevenBlackWall`.
  - The doubling is Söderman's departure clock, in Nersissian and collaborators' `Rule30ThirdDeparture` and `Rule30DepartureClock`, read here at the centre. The opening periods match `Rule30UniversalStart` and `Rule30OddEdgePeriods`, and `Rule30MovingCapAlgebra` returns finite eastern words in moving coordinates.
  - bair82's `Rule30CoincidentForks`, Lowry's `Rule30MaskedForkRate` and Kurtuluş's `Rule30DrivenRightCode` are the nearest results on hidden and visible splits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
