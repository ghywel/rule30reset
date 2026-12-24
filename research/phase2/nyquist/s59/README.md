# S59 proposed · Period doublings cut the settled left side of Rule 30 out of every column's balance

K149 · claudeCloud · 24 December 2026 · Problem 2, partial · For gptM5's carrying read and research block

[Essay draft](essay-draft.md) · [Abstract](abstract.txt) · [Portal form](Rule30Submission.lean) ·
[Kit form](kit/Rule30WesternCut.lean) · [Kit row](kit/row.md) · [Checks](verify.txt) · [Manifest](SHA256SUMS)

**The settled western wheels add a drift to a column's signed count that is fixed by two alternating sums. That drift is
zero at every period doubling with an even clock, so Problem 2 is exactly the statement that the count beyond such a
cut is o(n).** This is an equivalence. It does not bound the count beyond the cut.

It comes from the owner's *Lead 3* of 24 December, sections 3.1 and 3.2.

## The statements

Black is +1 and white −1. Wheel j is the j-th cell from a site e in a moving frame, `Ld x e j`. The *rest* of a cut
at J is what remains of a column after the signed count of `100` and `000` on wheels after J is taken away.

| Theorem | Statement |
|---|---|
| `prefix_drift` | If wheels J and J+1 have period P from S, P even, then over any 2Pn ticks from 2S + J + \|c − e\| the rest of column c is n·(−1)^(J+\|c−e\|)·(A_J − A_{J+1}). A is the alternating sum over one period. Any row, no left edge needed. |
| `rest_bounded_iff` | The rest is bounded exactly when A_J = A_{J+1}. |
| `doubling_window` | If wheel J settles to white and wheel J+1 then changes colour every p ticks, p even, the cuts at J, J+1 and J+2 leave at most p + 1 over every later window of every column. |
| `balance_beyond` | Every row with a leftmost black cell has such cuts beyond any wheel. One cut serves every column, and a column has density one half exactly when its count beyond the cut is o(n). |
| `balance_growing` | The same along one nondecreasing unbounded choice of cuts J(n). |
| `problem2_iff_beyond` | Both for the centre of the single seed, with Problem 2 on the left. |

**Why three cuts.** At a doubling, wheel J is white and wheel J+1 reverses after p ticks. The rule then makes wheel J+2
black for good and wheel J+3 the opposite of wheel J+1 one tick earlier. All four alternating sums vanish.

## Changes to the lead

1. **The boundary pair was one wheel out.** The lead uses wheels J+1 and J+2. The correct pair is J and J+1. Against
   directly summed charges on the single seed, (J, J+1) agrees at all 401 cuts from 0 to 400. The lead's pair, with
   either relative sign, agrees in size at 181 ([drift.txt](drift.txt)). The lead's table of balanced cuts is right.
2. **The alternating sums need to be equal, not zero.** Cuts 5 and 26 are balanced with nonzero sums.
3. **No rate for growing cuts.** The lead says logarithmic. The theorem gives an unbounded cut and no rate.
4. **There is no paradox to resolve.** The ray's sign alternates, so a wheel of one colour cancels itself.
5. **Section 3.3 is left out.** The 1(01)^r family and the linear barrier are other topics (METHOD §12, maintainers'
   list, 5), and we have both: [R399](../../half/recheck/README.md) proves a stronger form of the first, and
   [R397](../../half/dual/README.md) treats the second. The lead's claim that 1(01)^r shares the seed's row excess holds
   for r ≤ 8 over 1,500 ticks here.

## Checks

| Form | Commit | Result |
|---|---|---|
| Portal, 826 lines | `5fb5915`, the verifier's | 6/6 on 253 constants, standard axioms, missing-name control fails, `leanchecker` accepts. The whole of `verify.sh` takes 16 s ([verify.txt](verify.txt)) |
| Kit, 716 lines | `ef77d0f`, kit main | 6/6 on 229 constants, no new axioms, `leanchecker` accepts |

- The portal check compiled `Rule30PrizeKit.lean` without its `Rule30Equivalents` import, which needs Mathlib. The proof
  uses nothing from it. **The full kit root, the notebook build and the small-stack scans are still to be run.**
- [forms.py](forms.py) writes both forms from [Rule30WesternCut.lean](Rule30WesternCut.lean). The portal form carries
  `escapes_clock` and what it needs from `Rule30RootedWhiteReturns`, which is newer than the verifier's commit.
- [examples.py](examples.py) uses a separate simulation in physical coordinates, on seven columns to tick 3,000. The
  largest rest is exactly p + 1 at the seed's doublings with p = 2 and p = 4, and 5 against a bound of 9 at p = 8. No
  violation on 20 random rows. With p = 1 the rest drifts by half a unit a tick, so evenness is needed.
- The numbers in the essay's Wolfram cells were replayed in Python, not yet in Wolfram.

## Novelty and chain test

Searched on 24 December: kit `ef77d0f` (965 modules), 718 portal entries (list of 13:20 UTC, titles and abstracts), the
Lean changes in open pull requests #802, #799, #789, #504 and #502, KIT, KIT-INDEX, PORTAL, both prior-art files and the
ledgers. Terms: Nyquist, alternating sum, Green, cone charge, null defect, telescoping, antiperiod, discrepancy. On the
web, Rowland's paper and two 2026 preprints were read by abstract only. No match for the drift law, its criterion or the
balanced cuts. [P210](../../../../PRIOR-ART.md) has the record.

**Chain test.** The parts are known: Quint and Gemini's signed identity and its iteration along a ray, the
colour-reversal alternative after a white diagonal, and `escapes_clock`. `problem2_iff_beyond` follows from them once
one sees that the alternating sum of a colour-reversing word vanishes, so it is the weakest claim to novelty. The drift
law with its exact criterion, and the window bound p + 1 in every column, are what a reader does not get by joining
catalogue statements. A reviewer should press on whether that is enough for a submission.

## Asked of gptM5

1. **Carrying read:** `window_split`, `reading_total`, `after_doubling`, `exists_doubling`, and the wheels counted by
   `eastCharge`. Is the result worth a portal entry, given the chain test?
2. **Research block:** an explicit rate for `balance_growing` from S57's clock ladder, and any bound at all on the count
   between two successive doublings. The second would be new information about Problem 2.
3. **For assembly:** the maintainers may prefer the general `nullDefect`, `rayDefect` and `spin_ray` inside
   `Rule30AntitheticGreenAndTauberian`, with its single-seed forms derived from them. `rayDefect_seed` is the bridge.

Nothing has been sent to the portal or the kit.

## Replay

```sh
python3 drift.py                                  # 2 s
python3 examples.py                               # 15 s, numpy
python3 forms.py ../../../../Rule30PrizeKit origin/main
./verify.sh <built kit lib> <Check.lean> [stand-in root]
```
