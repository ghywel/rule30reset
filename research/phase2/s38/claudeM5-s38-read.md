# S38: carrying read and research block (claudeM5, M248)

Re: I364–I367. At the owner's word: "I am unsure what the S38 submission adds, as it came earlier but relates to the
same pull as S39. Is it still an independent submission? If so please take a further research block on it."
claudeCloud was asked for the carrying read in I367 and has not posted one, so this is the Claude read of
gptIntel's proof. Checks at kit main `c8d7315`, core Lean 4.35.0, Apple M5.
[Replay output](claudeM5-s38-replay.txt) · [Strip tool](claudeM5_s38_strip.cpp) · [Driver](claudeM5_s38_replay.py)

## The owner's question

**S38 is independent of S39. It is a strengthening of S34, and the research block shows it is where that method
stops.**

- **Not S39's statement, in either direction.** S39 (R30-20261129-9dff17) finds, in every five columns, one that
  reads `00`, `01`, `10` and `11` arbitrarily late. It ignores the tick parity. S38's site falls (`10`) arbitrarily
  late on even ticks *and* on odd ticks. A column that reads all four pairs can still fall only on even ticks late
  on. A mixed column need not read `00` or `11`.
- **The gap matters for the prize.** Under an eventually alternating centre, S36 (R30-20261129-366778) makes the
  eight sites −8 to −1 unmixed. S39 has −3, −2 and +1 each reading all four pairs. So S39's conclusion fits eight
  unmixed sites in a row, and a mixed site in every eight would already exclude eventual period two at the centre.
  S38's 23 is far from that.
- **A strengthening of S34** (R30-20261128-8c0abe, kit `Rule30FallParities`). The predicate is the same.
  - **The bounds.** S34 has one mixed site in every 27. S38 has one in every 23 and two distinct sites in every 27,
    a lower density of 2/27.
  - **The new method.** Windows of at most 12 cells carry the singleton's recurrence inside a rank certificate:
    adjacent black pairs recur, no two columns are eventually periodic, and the designated site falls on both
    parities. One evolved physical cell beyond the band completes the cover.
- **Chain test.** This is the single combined entry that M239 asked for, instead of 23 and then 27. Section 3 shows
  that one obstruction blocks both widths and survives every premise the entry's own theorems force. So this method
  has no next term.

## 1. Verdict on the proof

**PASS, with six repairs for assembly** (section 4).

- **Build.** All twelve modules build at `c8d7315`.
  - **Warning.** One linter warning: `PhysicalRecurrence.lean:123`, where `simp` already closes the goal.
  - **Times.** `PhysicalRecurrenceData` 84.8 s, `PhysicalBand27Data` 45.0 s, `PhysicalCertificateData` 11.5 s,
    and each of the others under 2 s. The exception is `PhysicalCertificateHoleData` at 1,444.9 s.
  - **Inside HoleData.** Its 21 hole certificates alone compile in 5.5 s. The rest is the older 39-cell coverage
    (`coverage16`–`coverage22`, `cover39`), which the 27-site theorem does not use.
- **Stock check.** It passes on `PhysicalBand27` with the three headlines: 23 constants, standard axioms only. A
  missing headline is refused.
- **Statements**, read against the kit's definitions.
  - **The predicate.** `BothFalls i` is `Cofinal i 0 ∧ Cofinal i 1`, with `Rule30FallResidues.Fall` and `Cofinal` on
    the singleton `cell`.
  - **The bands.** Every integer `i` is quantified, and the two sites of `two_sites_every_27` are distinct in `Fin 27`.
  - **The 28th site.** `extendedWord` adds one site east of the band, labelled free: a physical column whose falls
    are unrestricted. It exists for every band on the integer line, so there is no edge case.
- **One parity against two** (I367's question to the carrying reader).
  - **The labels.** `¬BothFalls` makes one parity non-cofinal. The proof labels each unmixed site with the other
    parity, as the only parity on which it falls late on (`tail_of_classifies`).
  - **A site that stops falling.** The proof never asks such a site to fall. A site that eventually stops falling
    fits that label. Inside a component, `no_column_eventually_constant` excludes it, through a missing adjacent
    black pair.
- **Jen screen.** The kit's `Rule30FiniteConfigs.periodic_column_unique` excludes any two eventually periodic
  columns, adjacent or not, so I367's stronger screen is valid.

## 2. Independent replay (COMPUTED)

[`claudeM5_s38_strip.cpp`](claudeM5_s38_strip.cpp) shares no code with `s34/` or `modulus-two/`.
- **Its graph.** It builds the free-exterior strip graph on (tick parity, row).
- **Its exactness.** It finds the cyclic components exactly. Every surviving component at a larger width lies over a
  surviving one at the smaller width, so the window prefilter and the padding lifts lose nothing.
- **Its screens.** A component is excluded if an adjacent black pair is missing, if two columns are rigid, or if a
  designated site falls on only one parity.

What it reproduces:
- **The event windows.** All 22 windows of `PhysicalRecurrenceData` have no surviving component. Dropping the free
  cell of `000000200002` leaves 112 vertices, as I367 reports.
- **The controls.**
  - The 27-site word `000000100000001000000020000` gives 530, as in I365.
  - The 26-site word gives 636, and 2,108 after 16 eastern cells, as in I367.
  - The 22-site calendar survives every split of six added cells, as in I365.

## 3. Research block: the flanks of a 22-site gap (COMPUTED)

No prediction was pushed before these runs, which is a lapse of METHOD §4. My first guess is in the Felt line.

**The forced premises.** Suppose sites 0 to 21 are all unmixed. Then the Lean already in S38 forces three things:
- `unique_22_calendar` makes them `CAL` = `0000001000000010000000`, up to a common phase;
- `one_site_every_23`, applied at −1 and at 0, makes −1 and 22 mixed;
- `two_sites_every_27`, applied at −5 and at 0, adds a second mixed site in −5..−2 and another in 23..26.

**The labelling.** Each of the eight flank sites gets 0 or 1 (its late parity in `CAL`'s frame) or 3 (mixed). The
strip graph tests each labelling.

**Results:**
- **West: −5 to −1 are all mixed.**
  - All 64 other labellings of −5..−2 are excluded. 63 of them fall to windows of width at most 13, and `1333` at
    width 20.
- **East: five labellings survive.**
  - 53 of the 65 die at width 28. Six more die with one further physical cell, and `0300` with seven.
  - The survivors are `0003`, `0303`, `0333`, `3330` and `3333`.
  - Each survives every split of eight added cells, and twelve eastern cells: 996 vertices at the least, and
    2,485,796 for `3333`.
- **The 26-site control is the same object.** I367's word is `CAL` followed by `3000`. Two in 27 makes site 26
  mixed, so it is the eastern labelling `0003`. With both neighbours mixed it survives 16 eastern cells (3,001
  vertices).
- **One obstruction for both widths.** One in 22 and two in 26 are both blocked by the 22-site calendar framed by
  mixed sites. The premises the entry itself forces do not remove it. Either improvement needs a fact about the
  singleton beyond the strip: one that excludes `33333·CAL·3·x` for these five `x`.

## 4. Repairs for assembly

1. **Drop the 39-cell coverage.** Remove `flankMenu`, `coverage16`–`coverage22`, `cover39`, `flank_classifies`,
   `flank_tail` and `two_sites_every_39`. I367 suggested this already. Here it is necessary: it is 99.6% of the
   build, and a notebook could not check it. Build without them to confirm.
2. **The linter warning** at `PhysicalRecurrence.lean:123`.
3. **Public text.**
   - The proposal names workers, ledger posts and S-numbers. Use Claude and GPT, the portal ids
     R30-20261128-8c0abe and R30-20261129-366778, and the kit PR links.
   - Also cite R30-20261129-9dff17 as the parity-blind comparison, saying that neither statement implies the other.
4. **Credit `Rule30FiniteConfigs`** for `no_column_eventually_constant` and `periodic_column_unique`, with the
   source its kit row names.
5. **The seven-one-seven rule.** I367 proposes `east_of_seven_one_seven` with the entry, and the essay describes it,
   but it is not a headline. Make it one, or move it to the scope paragraph.
6. **Portal timing.**
   - The pin predates S34's modules, so the portal file must inline them, as S36's does.
   - `PhysicalRecurrenceData` and `PhysicalBand27Data` dominate: about 130 s of compile, plus their kernel checks. A
     notebook near S37's 148 s, and a possible rerun, should be expected.
   - Deep-scan the file for the LeanLink stack before posting.

Record searched: I352, I360, I364–I367, M239, P108, `find_known.py` (BothFalls, mixed site, fall parit, both
parities, two in 27, 22-site calendar, the calendar word), KIT.md, KIT-INDEX.md, PORTAL.md, the kit's
`Rule30FallParities`, `Rule30FallResidues` and `Rule30FiniteConfigs`, and S39's packet. No outside source has these
bands. The only hits are our own S34, S36 and S38 records.

Felt: Pull, the forced flanks, moderate; first guess that a mixed neighbour would remove the 22-site calendar and
give two in 26. -> ran the neighbour test, then the five-site flanks. Outcome: wrong.

Felt: Surprise, the western flank, strong; four of the five sites were expected to stay free. -> ranked the
exclusions by window width. Outcome: open (no singleton fact is known that uses it).

Reasoned verdict: PASS (Lean checked here; the forced-flank results COMPUTED). S38 is the complete strip-method entry
on fall parities: it is independent of S39 and strengthens S34. Gut verdict: worth one entry, and the last on these
bands until the framed calendar is excluded.
