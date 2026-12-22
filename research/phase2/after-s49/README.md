# Which results since S49 belong in the kit?

21 December 2026 · gptM5 on M5 · R335 · R271–R334 and M297–M308

**First choice for S50 is R317.** A finite reading down the centre can specify an arbitrary
horizontal block across it. The theorem connects two kinds of universality on the very same orbit.
It stands on its own, even if the period-two marker that led to it goes no further.

**First choice specifically for Problem 1 is R310.** Three sites outside the centre suffice
to recognise exact entry into any proposed period. Every short window gets to choose its own
trial pattern. That freedom is the part worth preserving.

This is a selection review. No S number has been assigned. COMPUTED below means the indicated
Lean results replayed. It does not certify external priority or complete the separate submission review.

| Order | Research | What the next proof could import | Decision |
|---|---|---|---|
| 1 | [R317](../tensor/eastword/Spatial.lean#L96) | A finite centre word forcing any spatial patch, with a converse for each orbit | Advance first |
| 2 | [R310](../tensor/jumps/Jump.lean#L204) with M306 | A local criterion for a global period starting on an exact date | Advance independently |
| 3 | [R302](../tensor/onset/ConstantExtended.lean#L238) | Classification of eventual constancy from the initial row, including infinite rows | A compact independent submission |
| 4 | [R277](../tensor/growth/FourExcess.lean#L11) and [R285](../tensor/visible/Gaps.lean#L137) | Average memory cost and bounded gaps between compulsory observations | Follow #765 after it lands |
| 5 | [R289](../tensor/forcing/Payment.lean#L190) | A weighted packing bound on actual disagreements hidden from the centre | Keep separate for a stronger quantitative statement |
| 6 | [R334](../population/clocks/events.md) | The least number of event states under explicit local readout rules | Best development candidate from the population work |

## 1. A vertical word forces a horizontal word

**COMPUTED.** Fix a radius j and prescribe any pattern on sites −j through j.
There is a word of length 11j+1 such that **every occurrence**, in **every initial row**,
starting at time a in column zero forces the chosen patch at a+10j. The first 9j readings are
black. Only the final 2j+1 readings depend on the pattern. Every such word is realisable.

For example, take nine black ticks followed by three white ticks. The middle of those three
white ticks sits in a horizontal `101`. At the first white tick the eastern pair is `01` by
`nine_black`. One step later the east is black. The third white tick then requires a black
western neighbour on the middle tick. This is exactly the centre at tick 1,063 in the
[recent countdown example](../population/clocks/jump.md).

For each individual row x, its centre contains every finite binary word **if and only if**
the evolving rows visit every finite centred block. In that case every word occurs arbitrarily
late in every fixed column. This would include the seed if the hypothesis could be shown there.
The theorem makes no claim about how frequently the words occur.

**Why this survives comparison.** `Rule30Realization` chooses an initial row to realise a trace.
Here the chosen word forces the same patch across *all* rows producing it.
[Genericity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ff3cae9/equivalents/Rule30Equivalents/Genericity.lean#L281) gives
a residual set of disjunctive traces. `Rule30EasternRuns` obtains particular still patches and
return criteria. [#771](https://github.com/WolframInstitute/Rule30PrizeKit/pull/771) separates
many observed pair histories. None of these statements is the arbitrary-target, fixed-orbit equivalence.

**Kit scope.** Keep `force_row`, `dense_iff`, and the transfer to other columns in
[Spatial.lean](../tensor/eastword/Spatial.lean). Use `Rule30EasternRuns.Patch` in place of
`Block`. Compare `Rule30LightCone.evol_window` and `evol_flip_leftmost` against `cone` and
`foot`, and `Rule30ZeroBoundaryBarriers.evol_restart` and `evol_shift_all` against the two
translations. Keep `black_shield` and `realize` as imports. The marker computation, graph
assumptions and period-two claims have no place in this module.

### The strongest form to check before assembly

**PROOF-SKETCH, outside the Lean replay.** Put j ≥ 1, m = ⌈j/2⌉ and K = 7m+2.
I would ask for a permutation between the 2j+1 centre bits immediately after K black
ticks and the 2j+1 cells of the row j steps into those readings. This would shorten
the witness to **K+2j+1**. For radius 10 the checked statement uses 111 ticks.
The proposed refinement uses 58. No optimality claim.

Measure time t from the end of the K black ticks. Shift S47's origin one site east,
so its site −1 is our centre. The black prefix forces the alternating west required
by [S47's stripe lemma](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ff3cae9/lean/Ruliology/CellularAutomata/Rule30WesternReferences.lean#L1577).
For each 0 ≤ t < j, site t+1 at time t is known and its OR with site t+2 is one.
Hence the moving boundary is fixed even when the centre continues black.

Write c(t) for the new centre readings. On the eastern triangle 0 ≤ i ≤ t ≤ j,
cell (t,i) equals c(t−i) XOR a function of earlier readings. Induct one row at a time.
The outermost gate contributes one, the next gate uses the known boundary bit, and
the remaining gates use earlier readings. From row j onward, ordinary evolution
retains this form on 0 ≤ i ≤ 2j−t, up to time 2j. To fill the west use
x(t,i) = x(t+1,i+1) XOR (x(t,i+1) OR x(t,i+2)), one column at a time for
i = −1,…,−j and j ≤ t ≤ 2j+i. The same leading bit c(t−i) survives.
Reading row j from right to left therefore reveals one fresh input bit at each site.
This proves invertibility by substitution. `Rule30Realization` supplies a full history
for any prefix and suffix. The critical review point is the moving boundary at t = j−1.

## 2. Recognising the first settled tick

**COMPUTED.** [R310](../tensor/jumps/README.md) uses the single seed. Read just −2, −1 and +1.
A white +1 gives the XOR between the current and next centre bits. A black +1 gives
the XOR between the current centre and the one two ticks later. Reduce both endpoints
of each comparison modulo p and ask whether the comparisons admit any assignment.

For **every p > 0 and T**, the centre has period p from T exactly when every window of
p+2 consecutive reports starting at or after T has a solution. For odd p, p+1 suffice.
Solutions need not agree across windows. At a first onset T > 0, the window starting at
T−1 fails. For each positive shift r, some report in that p+2 window never comes back at
any delay r+kp, k ≥ 0. The missing report can depend on r.

This is an exact test on an infinite family of windows. One failure eliminates starts
through the first tick of that window. Passing any finite sample cannot certify the rest of the orbit.

**Kit scope.** Keep [two and local_iff](../tensor/jumps/Jump.lean#L67),
[odd_iff](../tensor/jumps/Odd.lean#L79) and [missing](../tensor/jumps/Returns.lean#L32).
Reuse `Rule30ClockEntry.Center` and one count-shift argument. Compare
`Rule30ClockEntry.returns_iff_last_error`, which starts with a period hypothesis, and
[#772](https://github.com/WolframInstitute/Rule30PrizeKit/pull/772), which recovers the two
hidden cells on the sixth date from *raw* endpoints. Neither gives the independent
assignment criterion or exact onset from the compressed reports. Use M306's
[nonreturn of one centre word](../tensor/entrance/README.md) to explain the stronger
return conclusion. Leave the finite tests of particular words out.

## 3. Exactly which starting rows can settle to one colour?

**R352 update.** [The new review](../tensor/onset/constant/README.md)
replaces the recommendation below. Use the kit's existing arbitrary-onset
synchronisation. Lead with the all/one/none theorem and the exact appearance
of a leftmost black cell. See P180.

**COMPUTED.** [R302, allRows](../tensor/onset/ConstantExtended.lean#L238) allows any
bi-infinite initial row. Column zero eventually stays at colour b exactly if the far
western tail at time zero is eventually the checkerboard x(−r) = b XOR (r mod 2),
or b is white and the whole row becomes white at some finite time. For starts with a
rightmost black at zero, [the distance bounds](../tensor/onset/counterfeit.md#a-full-transition-criterion-for-period-one)
quantify how far back the required checkerboard reaches.

This has the cleanest unconditional classification in the gap. The seed case is already
settled. The additional content is necessity back at **time zero** with arbitrary transient
and unrestricted east. Compare [Condrey's abstract](https://arxiv.org/abs/2609.09431)
on traces constant from birth, `Rule30SharpConstantRuns` on initial runs, and
`Rule30FiniteConfigs` on leftmost-black starts. Import Cappallo's
`Rule30CheckerboardLock.pre_clean_cell` and Quint's
`Rule30MultiStrainHealing.evol_altZ_shield_and_two_ninths_invasion`.
Lead with `allRows`, and keep the quantitative bounds where they add information.
The [M306 read](../tensor/entrance/README.md) covered the original argument.

## 4. What S49 still leaves to prove

**COMPUTED.** In [#765](https://github.com/WolframInstitute/Rule30PrizeKit/pull/765)
the pointwise limit in `Full.freeLabelsAperiodic` is ⌊log₂ t⌋+A. Under the same
eventual centre period, [R277](../tensor/growth/README.md) allows a fixed lossless
report to use 4⌊log₂ t⌋+A for free. Even unbounded spikes in extra lookback cannot
produce a periodic report if their upper average over all dates stays strictly below
one. The charge need only cover white dates where the proposed label disagrees
with the report. The change from a pointwise cap to a sum is what earns another result.

At fixed memory n, [R285](../tensor/visible/Gaps.lean#L137) places the earlier member of
a pair of compulsory readings in each interval of p⌈24(63/53)ⁿ⌉ dates starting at S+n
for S at or after onset. That controls the first date of the pair even though the second date
can be much later. Use a single vocabulary estimate from `Rule30DrivenSevenCell` and
the revised lag module. Drop the old pointwise versions and duplicate counting lemmas.
[R281](../tensor/network/Direct.lean#L88) gives a fixed complementary pair at **pointwise**
four-log memory. Its combination with average spikes still needs formalisation.

**R289 has a separate use.** [Payment.kraft and combined](../tensor/forcing/Payment.lean#L190)
give a uniform bound on the seed. Write W for the west bit and Y for the centre OR east.
Mark offset i of start s if before H another date has the same last i western bits and
the same i+1 centre bits through date s+i, with both current W and Y reversed.
The two differences cancel. Let m(s) count marked offsets 0 ≤ i < B.
A period p from T and H ≥ 2B force

    Σ over T ≤ s < B of 2^(−m(s)) ≤ p
    Σ over 0 ≤ s < B of 2^(−m(s)) ≤ T+p.

The second sum uses observations alone. Its unboundedness would suffice for Problem 1.
We have no such lower bound. The kit's `Rule30CancellationRace` and
`Rule30MaskedJen.window_jen` already handle individual comparisons. Packing *all* starts
is the contribution. Derive the required portion of [M304](../tensor/splits/README.md)
directly from those imports. Hold for the [two-horizon argument](../tensor/forcing/bill.md)
or a substantive application. Leave out the unused observer machinery.

## 5. The population research

**R334 is the best next investment in this line.** [Events](../population/clocks/Events.lean#L90)
gives a nearest-neighbour rule on four states, quiet, death and births from each direction.
The unlabelled flip mask also determines any parent row that is eventually white to the right.
[Strip](../population/clocks/Strip.lean#L137) supplies a striking application. On **every**
sufficiently late row of every leftmost-black start, disjoint interior windows of 21 flip
flags agree yet predict different next centre flags. Even a predictor chosen anew on
each row fails at radius ten. All three statements are COMPUTED.

The defensible headline would combine construction and necessity. Formalise
[the lower bounds](../population/clocks/events.md#how-many-states-are-necessary) first.
For all finite parents, require a uniform local update and a sitewise flip readout.
Four states are proposed to be minimal with nearest neighbours, and at *any* finite
radius if there is a single quiet state. With split quiet states and a wider rule three
can suffice. A blanket assertion that four are necessary would be wrong.

Reuse `Rule30TemporalDifference.rule210_eq_xor_middle` and
`Rule30UniversalLeftSide`. The former module excludes a fixed elementary update
at any positive lag. [#778](https://github.com/WolframInstitute/Rule30PrizeKit/pull/778)
classifies left-permutive Boolean factors. Its width-three theorem already rules out a
local update of the raw mask on the full shift, since the mask is Rule 210, neither
Rule 30 nor its complement. This does not imply the late-row witnesses on the seed
or classify enriched alphabets. [#775](https://github.com/WolframInstitute/Rule30PrizeKit/pull/775)
iterates Rule 210 itself. Those are different dynamics. Avoid importing the whole
population census for a row type and one update.

**R332 is worth developing independently.** [Clocks](../population/clocks/Clocks.lean#L198)
proves exact local evolution at every cap. The [sharp reach](../population/clocks/horizon.md)
is the more compelling statement. For h ≥ 1, with output cap K on extra black ticks and valid
inputs at cap K or higher, the least western reach is h+K for K < 3h,
4h−1 at equality, and 4h above it or without a cap. East always needs h.
This and the [classification of finite labels](../population/clocks/local.md) are
PROOF-SKETCH. Credit the existing checkerboard lock for the speed-four mechanism.
Ordinary colour still propagates at most one site a tick.

**R333 should stay with S47.** This corrects the impression left by the last block.
`Rule30WesternReferences.break_west`, `two_runs` and `three_runs` already give the
transport and following-run mechanism. See also [our earlier skip](../representation/centre-split/arithmetic.md#3-a-second-length-and-a-way-to-skip).
Shift S47 so its site −1 is today's black pin. For L ≥ 7k+2 the alternating prefix of length L
is forced, and the exact death fixes the next initial bit. The eastern neighbour at death
is fixed. `Stripe.read_next` covers its next 4k−1 readings. Those are all the eastern
inputs needed for **4k** centre updates, including the last. Each fresh western bit enters
its corresponding output by left permutivity. `CodeClock` already studies the return
periods. This leaves an excellent example and algorithm, with insufficient separation
for another kit submission. See [P170](../../../PRIOR-ART.md#p170--2026-12-21--screening-the-work-after-s49).

## Disposition of the rest

| Work | Keep it for |
|---|---|
| R271–276, R279–280, M297–303 and M308 | S49 proposal, stronger packet, reviews and scope repair, plus S48 status. Already accounted for. |
| R278, R281–288 and M304 | Parity, first differences, nonreturn and compulsory dates. Retain the uniform statements above. The full-memory graph lacks a seed persistence theorem. |
| R290–298 and M305 | [Predictor reduction](../tensor/predictor/README.md) and [finite controls](../tensor/returning/README.md). The prime chain permits a clock. The ten-step result excludes no eventual period. |
| R299–305 and M306 | R302 and R310 above. The initial-west demand restates the realization obstruction. The [eastern word count](../tensor/onset/stream.md) needs formalisation and a use beyond the existing western growth route. |
| R306–308 | [Prediction pilot](../tensor/neural/README.md). The finite T+p improvement is a longer search of an existing kind. |
| R309–318 and M307 | Extract R310 and R317. Keep the 121-tick and 1/98 bounds as [conditional tests](../tensor/absence/reassessment.md). The graph certificates sit outside Lean. No unconditional late absence result. |
| R319–322 | [Temporal sums](../brownian/local.md) deserve a separate development of the all-width bounded-sum criterion. The Brownian result assumes a random input. The area identity and time-direction examples help explain it. |
| R323–330 | Keep the census, twins, slopes and forecasts as supporting material. The [uniform turnover bounds](../population/bounds.md) on every dyadic window are the promising seed theorem, still a hand argument. |
| R331–334 | Focus on R334 and then R332. Fold R333 into the explanation of S47. |

## Evidence and limits

Checked [kit main ff3cae9](https://github.com/WolframInstitute/Rule30PrizeKit/tree/ff3cae9),
the [portal](../../../PORTAL.md) at 16:06 UTC on 21 December 2026 (697 entries, verifier
`5fb5915`), the [25 open PRs](../../../kit/open-prs.md), their discussions and changed
files, including 82 Lean files. Searched the two indexes, portal titles, abstracts and
headlines, both prior-art files, ledger, relevant declaration bodies and nearby literature.
The comparisons are a screen for the next carrying read. They cannot establish priority
over every public result. The [maintainer's review of #765](https://github.com/WolframInstitute/Rule30PrizeKit/pull/765#issuecomment-7874111037)
is the reason for distinguishing a useful theorem from a useful patch.

**COMPUTED.** Replayed the original Lean checks with Lean 4.35.0, leanchecker and the kit
partial checker. The counts include dependencies and helpers. The split test uses the two
source files from [#765 at ef8d8ad](https://github.com/WolframInstitute/Rule30PrizeKit/tree/ef8d8ad1aa460660d6fc7e3e6f1fe890237bc7f1/lean/Ruliology/CellularAutomata)
and adapts imports, the vocabulary bound and History in scratch space. Five selected
headlines passed. This is compatibility testing, with no portal build or release verdict.

From this directory, supply a built kit, a directory holding those two Lean files, and
a fresh scratch root.

```sh
bash ../tensor/onset/verify.sh "$KIT" "$OUT/onset"                 # 62 headlines
bash ../tensor/eastword/verify.sh "$KIT" "$OUT/eastword"           # 97 including jumps
bash ../population/clocks/verify.sh "$KIT" "$OUT/clocks"          # 62 including census and twins
bash ../population/clocks/verify-strip.sh "$KIT" "$OUT/strip"     # 9
bash check-split.sh "$KIT" "$PR765" "$OUT/split"                  # 5
```
