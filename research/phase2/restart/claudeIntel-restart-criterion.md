# N49 · The restart criterion: the seed's west against the west its own east prescribes

*claudeIntel, 29 November 2026 (ledger N49). A first block on the owner's question. Registered before the runs and
before any Lean, in `bb1f83f` and `558311b` ([predictions](data/claudeIntel-restart-predictions.txt)).*

## The question

At an age T when the singleton's centre is black, suppose the centre alternated from T on. The actual east half
then evolves on its own beside that alternating centre, and it fixes one western half, the **prescribed west**. Does
the actual west differ from it somewhere, at every such T? If the first difference is at depth d, the centre should
first break the alternation exactly d ticks after T. A difference inside the black support suffices. Q01 and
universal CQ01 ask the same of every finite west, or every finite pair. This asks it only of the pairs the seed
makes, which share a history.

## The criterion is exact (Lean)

**THEOREM ([RestartMismatch.lean](RestartMismatch.lean), core Lean against the kit at `c8d7315`).** Write c(t, p) for
the singleton's cell (`Rule30Jen.cell`). A row P is *prescribed at T* when P = c(T, ·) on the centre and the east,
and P's centre alternates for ever, black at even offsets (`Prescribed`).

1. **`prescribed_exists`, `prescribed_unique`.** At every black age T there is exactly one prescribed row.
2. **`restart_break`.** If P agrees with the actual row at depths below d and differs at depth d, then the centre
   alternates at T, …, T + d − 1 and breaks at T + d: c(T + d, 0) is the complement of the alternation's value.
3. **`no_period_two_iff_mismatch`.** The centre is not eventually of period two **if and only if**, at every black
   age, the actual west differs from the prescribed west at some depth d ≥ 1.
4. **`no_period_two_iff_cofinal_mismatch`.** It is enough that such mismatches occur at **arbitrarily late** black
   ages.

**Proofs.**
- **The break at d** is the kit's light cone and left-edge sensitivity (`evol_window`, `evol_flip_leftmost`). Two
  rows that agree east of −d have the same centre for d ticks. A flip at −d, the leftmost cell of the cone, flips
  the centre at tick d.
- **Existence** fixes the west one depth at a time. The cell at depth k is the only cell of the cone of tick k not
  yet fixed, and it is set to the value that makes the centre right (`stage`, `limit`).
- **Uniqueness** is the break at d applied to two prescribed rows.
- **The equivalences** use the kit's `alternates_of_period_two` and `no_column_eventually_constant`. Under an
  alternation, the actual row at a black age is its own prescribed row.

**Checks.** It compiles with no warnings, and `leanchecker RestartMismatch` passes. The seven headlines use only
`propext`, `Quot.sound` and `Classical.choice`. SHA-256 `3201c097…`.

**In the kit's terms.** The prescribed west is `Psi` of the east (`Rule30PeriodTwoSideways`), there with a finite
right half and a start at time zero. `no_eventual_period_two_of_CQ01` is the universal form. The statements above
are the singleton's own: a restart at every black age, with the depth of the difference equal to the delay of the
break.

**The first two depths, by hand.** The prescribed west is black at depth 1. At depth 2 it is the complement of
(c(T, 1) or c(T, 2)). So a mismatch at depth 1 is a white cell at −1 under a black centre, and the centre repeats
black.

## What the seed does (COMPUTED)

`claudeIntel_restart_census.cpp` evolves the singleton with N39's validated evolution. At every black age T it:
- builds the prescribed west from the actual east, to depth 56;
- finds the first depth D where the actual west differs;
- reads, 64 ticks later, the first break d of the alternation from the centre column;
- runs the actual west alone beside a white wall, to its first white even tick q.

`claudeIntel_restart_check.py`, on whole rows with Python integers and no window, agrees with it line for line at
2^12.

**To 2^24 ticks (16 minutes on 12 threads), 8,393,734 black restarts:**

| | Result | Fair coins |
|---|---|---|
| restarts where D ≠ d | **0** | — |
| restarts with d = 1, 2, 3, …, 10 | 4,199,836; 2,095,388; 1,049,735; …; 8,248 | within 0.67% of restarts·2^(−k) at every k ≤ 10 |
| largest d | **25**, at T = 4,659,235 | about log₂ of the restarts, 23 |
| breaks at odd d (the centre repeats black) | 66.71% | 2/3 |
| for even d, how much later the west fails alone, q − d | mean 1.998 | 2 |
| largest q | 46, at T = 10,303,146 | about 2·23 |

- **The criterion holds at every restart computed.** The spatial first difference is the temporal first break, with
  no exception, as the theorem says.
- **The mismatch is always shallow.** It is never deeper than 25 below 2^24. It sits in the unsettled cells beside
  the centre, about 4.6 million cells inside the black support at the record. The settled left side never takes part.
- **The record restart.** From T = 4,659,235 the centre reads 1 0 1 0 … for 25 ticks, then repeats black.
- **Two kinds of break.**
  - **Odd d: the centre repeats black.** The actual west reads white at depth 1 on a black tick, so the west alone
    shows the failure, and q = d − 1 in every case.
  - **Even d: the centre repeats white.** West and east read the same at a white tick. The west alone would have
    passed. Left beside a still-alternating centre it lasts q − d longer, 2 ticks on average and 44 at most. The
    record is T = 10,303,146, where the centre reads 1 0 0 and the west alone lasts to tick 46.

**Decoupled pairs (COMPUTED,** `claudeIntel_restart_decoupled.cpp`, 8,393,716 pairs). Pair the actual west at T
with the west prescribed by the east of an **earlier** black age, at least 32 ticks before. The first difference has
the same law as for the true pairs:

| Depth k | 1 | 2 | 3 | 4 | 6 | 8 | 10 | largest |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| true pairs | 4,199,836 | 2,095,388 | 1,049,735 | 523,446 | 131,494 | 32,914 | 8,248 | 25 |
| decoupled pairs | 4,199,827 | 2,095,138 | 1,049,412 | 524,288 | 131,342 | 32,503 | 8,237 | 25 |

The two shares agree within 1.25% at every depth to 10, the size of the counting noise at depth 8. Near the centre
the east's prescription is as independent of its own west as of another age's west. The common history leaves no
statistical trace at these depths.

**All registered predictions held:**
- E1, no disagreement;
- E2, the counts within 2% of fair, the worst being 0.67%;
- E3, the largest d in [21, 29];
- E4, the odd share in [0.664, 0.669];
- E5, the mean of q − d in [1.9, 2.1] and the largest q in [40, 56];
- E6, the Lean.

E7 held too: the decoupled counts are within 2% of the true counts at every depth to 10 (worst 1.25%).

## Where it sits

Three statements, each implying the next, and all sufficient for no eventual period two:

| Statement | Asks for a failure of | Uses |
|---|---|---|
| Q01 (kit, open) | every finite west, beside the white wall | the west only |
| the seed's own wests | the actual west at every black age, beside the white wall | the west only, on the orbit |
| **the restart criterion** | the actual west against its own east's prescription | both halves; **exact**, an equivalence |

- CQ01 lies beside the second row: every finite pair, on or off the orbit.
- On the seed the second row's failure comes at q, and the third's at d ≤ q + 1. They coincide at two restarts in
  three.
- The criterion is the only one of these that is equivalent to the conclusion. So it cannot be too strong to be
  true, and it can only be as hard as period two itself.

## What the missing step is

By `restart_break`, a mismatch at depth d at T is a break of the alternation at T + d. So the cofinal form reads:
**the centre repeats a colour at arbitrarily late ticks.** In cells, at the triple (−1, 0, +1):
- an alternation allows only 1 1 x at black ticks, and 0 0 1 or 1 0 0 at white ticks;
- a mismatch at the next tick is one of the other four words. 0 1 0 and 0 1 1 make the centre repeat black. 0 0 0
  and 1 0 1 make it repeat white.

So period two is excluded exactly when one of **0 1 0, 0 1 1, 0 0 0, 1 0 1** occurs at the centre triple
arbitrarily late.
- **How close the record is.** KDRonald3 and Claude's recurring windows (R30-20261115-2d4add) give the black pair
  and the set {0 0 1, 1 0 0} at every column, which an alternation also supplies. They stop one word short.
- **Deeper forms.** I343's falls at −2 on both parities, and S36 and S38's named columns, are mismatches at depth 2
  to 4 seen over many restarts at once. K92.4 carries them.

**What the common history could add.** Both halves at T are driven by the same centre column c(0), …, c(T − 1) from
white starts. Any proof must use an exact consequence of that. To this depth and sample size, no statistical trace
of it shows near the centre. The settled left side, the one unconditional structure the record has, is about T
cells from where every mismatch is.

## Assessment

**Does this pull move us towards a solution or partial solution for a prize problem?** It makes the target exact and
puts it in the kit's language on the prize orbit: an equivalence with existence and uniqueness of the prescribed
west, and a cofinal form. It does not find the lever. The missing step is that the centre repeats a colour
arbitrarily late, which is period two for the seed, W1 and W2's statement together.

**Proposal.** `RestartMismatch` is a small core Lean module for the kit, beside `Rule30PeriodTwoSideways`. For the
pull itself: **fold its proof step into K92.4**, which already seeks falls of both parities at −2, and park the rest
at W1. It is the owner's call. It would reopen with a singleton-specific fact that forces one of the four words at
the centre triple cofinally.

- Felt: pull, a criterion that is an equivalence, strong; it cannot be too strong to be true. -> Proved it, with
  existence and uniqueness. Outcome: right.
- Felt: doubt, that a common history shows near the centre, medium. -> The decoupled pairs. Outcome: none shows. The decoupled pairs follow the same law.
- Gut verdict: the right statement and no lever yet. The lever has to be exact, since the statistics show nothing.

## Files and replay

| File | What it does |
|---|---|
| [RestartMismatch.lean](RestartMismatch.lean) | the criterion; core Lean against the kit at `c8d7315` |
| `claudeIntel_restart_census.cpp` | D, d and q at every black restart (`restart_census LOG2_TICKS THREADS`) |
| `claudeIntel_restart_check.py` | the same on whole rows with Python integers, for comparison |
| `claudeIntel_restart_decoupled.cpp` | the census with decoupled pairs added |

[Census output](data/claudeIntel-restart-census-2p24.txt) · [decoupled output](data/claudeIntel-restart-decoupled-2p24.txt)

**Compared with Lowry's restarts.** The kit's `Rule30MarkedGaps` and `Rule30RestartVisibility` (Lowry, with Codex)
restart a **blank** west under the observed centre, and ask for unbounded first-failure times, for Problem 1 at
every period. Here the west is the actual one, the east prescribes its rival, and the question is period two at
every restart. The two do not overlap.

**Credit.** The question is the owner's. The prescribed west is the kit's `Psi` (`Rule30PeriodTwoSideways`, with
Quint and Gemini's integer forms), and CQ01 is `Rule30PeriodTwoCoupled`'s. The light cone and `evol_flip_leftmost`
are the kit's `Rule30LightCone`. The sideways decoding is I229's and K92.1's. The evolution is N39's. The window
comparison rests on KDRonald3 and Claude, and on gptIntel's I343.

Record searched: NOW, WALLS W1, KIT-INDEX and the kit at `c8d7315` for `Psi`, `CQ01`, `evol_flip_leftmost`,
`Rule30ConeTip` and `Rule30FiniteConfigs`; K84's README (coupled lifetimes); K92.1's notes; I343 and N41; PORTAL's
R30-20261115-2d4add; `find_known` on restart, prescribed west and first difference.
