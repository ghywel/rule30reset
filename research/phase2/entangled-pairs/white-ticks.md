# White centre ticks and partners farther west

The ordinary singleton starts with just site 0 black. A forecast at age $t$ may read its specified observers through age $t$. To decide what those readings determine, compare all full Rule 30 histories compatible with them. The actual singleton supplies the readings and the check on each forecast.

## Exact calls after the western strip is recovered

Write $L_t,C_t,E_t,F_t$ for sites $-1,0,+1,+2$. The pair at −64 and 0 knows $L_t$ from age 336 onwards, with continued readings at both endpoints. If $C_t=0$, Rule 30 gives $C_{t+1}=L_t\mathbin{\mathrm{XOR}}E_t$. Thus a prediction at this tick is exact precisely when the available observations determine $E_t$. One newly disclosed bit from +1 settles every remaining ambiguity. On black ticks the eastern bit drops out. [Kernel proofs](WhiteTicks.lean) · [Western recovery certificate](wide-strip-cert.md)

**An exact white call from two consecutive white readings.** Suppose $C_{t-1}=C_t=0$ and $L_{t-1}=1$. The observed update at $t-1$ reveals $E_{t-1}=1$. This black value masks +2 in the next update of +1, so $E_t=C_{t-1}\mathbin{\mathrm{XOR}}1=1$. Therefore $C_{t+1}=1-L_t$. On the actual singleton, take $t=340$. The recovered left neighbours at ages 339 and 340 are both black. The two observed centre readings are white. The rule therefore calls the white reading at 341 exactly from data through 340.

**More exact calls from a longer history.** With $m$ consecutive recovered adjacent readings, allow every length-$m$ initial eastern word. Evolve the shrinking cone for +1 under the observed centre drive. After any past white, discard words whose +1 cell would give the wrong observed centre update. At the forecast tick retain both possible +1 colours unless all compatible words give the same one. Every discarded word violates an observed update. For the −64 pair, from ages 344 through 8,192 there are 3,923 white centre ticks. Nine adjacent observations suffice on 2,073 of them (52.84%). The two-white rule accounts for 983 of those. The other 1,850 are unresolved by the nine-observation calculation. [Exact enumerator](white_ticks.py)

**A genuine limit at age 348.** The singleton and the initial row black only at $\{0,120\}$ agree at every site $p\le0$ at every age from 0 through 348. At 348 the centre is white. At 349 it becomes black from the singleton and stays white from the altered seed. The complete western history up to 348 therefore leaves this answer ambiguous, even with a western partner farther away. The Lean witness compares the centre prefixes by a packed recurrence and lifts the agreement to the whole west by induction. In the corresponding scan through target age 2,048, perturbing each eastern seed site in the light cone produced 80 distinct first-arrival target ages, 55 of them after 336. The first-arrival test witnesses some ambiguous calls and leaves others open. [Physical witness in Lean](WhiteTicks.lean)

## One extra observer can complete the forecast

Reading +1 on the unresolved ticks is the shortest direct supplement. Looking one tick earlier, $E_t=C_{t-1}\mathbin{\mathrm{XOR}}(E_{t-1}\mathbin{\mathrm{OR}}F_{t-1})$. Once $E_{t-1}$ is known, a black value screens +2 and a white value passes it. This gives an indirect alternative with a single extra observer at **+2**. At the first white tick after western recovery, the pair learns the value of +1 as soon as the following centre bit is observed. From then on, sites 0 and +2 suffice to update +1, and the western pair continues to update −1. All further centre updates are exact.

For the −64 pair, use the white centre at age 338 and the next centre reading at 339 to initialize. The three observers at −64, 0 and +2 can then give exact forecasts from age 339 for targets starting at 340. They need ongoing readings. The proof uses the rule's two local recurrences and works for any background with an already recovered western strip. The third observer supplies the specific missing side of the channel. [Observer at +2](WhiteTicks.lean)

**R156.** The +2 observer now has a sharp three-update recovery formula once −1 is available, regardless of the centre’s colour at the start. The same formula gives a finite all-colour mistake budget before a western strip has locked. [Three-observer result](three-observers.md)

## Replaying the frozen experiment

The nine-reading filter made 2,067 and 2,020 white calls certain in the two held-out windows. The frozen model got every one of them right. To test longer histories, append the model's actual guess as a hypothetical next reading. The eastern triangle SAT instance has the recovered −1 history, the observed centre history through the forecast tick and only that proposed outcome. Its answer can only change a forecast when the original guess is impossible. Auditing the original mistakes supplies the count without changing or retraining the frozen table.

| Adjacent observations | Certified corrections, window 1 | Certified corrections, window 2 | Correct across both |
|---:|---:|---:|---:|
| Original frozen forecast | — | — | 15,183 / 16,384 |
| 9 | 0 | 0 | 15,183 / 16,384 |
| 16 | 36 | 46 | 15,265 / 16,384 |
| 28 | 77 | 94 | 15,354 / 16,384 (93.71%) |

The longer runs use exact SAT instances, with independent proof replay on two concrete repairs. At target 17,049 the past makes the frozen white guess impossible within 16 observations. At target 17,207 the 28-observation test certifies the black answer. CaDiCaL generated textual LRAT for both and CakeML's checker printed VERIFIED UNSAT for both. Their proof digests are respectively `6fdfa84a69c632e497417569b50223106dd172e803461edbdbbc505f48761f3e` and `0f31eeb4e653720cc3fd63e33fa89d015a46ba6534d10568717fddabff1b8cc2`. The score concerns these two finite, prespecified windows. [Short exact replay](white_transfer.py) · [Longer mistake audit](white_errors_sat.py)

## Distance and powers of two

The width-64 example uses 63 hidden bits, which fit comfortably in an unsigned 64-bit word. The original interval also has just 23 free choices in the initial 63-tick temporal reconstruction. The theory itself works at every width.

| Western observer | Observation starts | Full interior certified by |
|---:|---:|---:|
| −61 | 222 | 320 |
| −63 | 222 | 328 |
| −64 | 222 | 336 |
| −65 | 222 | 334 |
| −67 | 222 | 335 |
| −71 | 222 | 345 |
| −80 | 37,228 | 37,340 |
| −96 | 37,228 | 37,372 |

The first three replay with the existing 64-bit exhaustive verifier. The larger gaps use the same recurrence with unsigned 128-bit storage. Gap 80 uses 21 free temporal bits and ends with 20 surviving starts, all with interior `0x756841b20a39f53acd56`. Gap 96 uses 28 free temporal bits and ends with 60, all with interior `0x2d8ceac219d18d4c5adaaa46`. These are sufficient lock ages on the specified intervals. In particular the farther observer at −67 certifies one tick earlier than −64 on their common interval. Recompile `wide-strip-cert.cpp` with an optimizing C++20 compiler. Run `cert 65 222 190`, `cert 67 222 190`, `cert 80 37228 200` and `cert 96 37228 260`. [Exhaustive verifier](wide-strip-cert.cpp)

**−128 gives eventual exact black forecasts.** Apply the earlier all-width theorem to the 127 hidden bits. Maintaining compatible interiors and calling only when every remaining candidate has the same black-tick answer produces no wrong calls. Every black-tick abstention removes at least one candidate. The total is finite, bounded by $2^{127}-1$. The majority version gives at most 127 black-tick mistakes. This guarantees eventual perfection on black ticks without giving a date or establishing full strip recovery. The direct finite-horizon and black-heavy-window width-128 certificate searches are still open. [All-width Lean theorem](StripExperts.lean#L216) · [Width-128 SAT encoding](wide_sat.py)

**−128 cannot match the earlier calls from the same cold start.** With the first observation at 222, there are only 115 readings per endpoint through age 336. With $m<128$ readings of each, the westernmost seed sites of the $m$ west readings are −128 through $-128-(m-1)$. For the centre readings and the proposed next centre colour they are $0$ through $-m$. They are all distinct. Each cell is its westernmost seed bit XOR a function of the seed bits farther east. Assign these pivots from east to west to realize any word of both histories and either next centre colour. Thus no forecast can be certain before observation age 349 for this cold start, even on an observed black tick. Observations made before 222 would change the constraint. [Earlier distinct-pivot bound](predictive-all-gaps.md)

[The connection with western reset words and every-k excursions](western-reset-readout.md) gives a two-tick forecast using the strip before either target is read.
