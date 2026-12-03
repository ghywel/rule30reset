# Who breaks the gate at the centre, what the centre hears from the east, and what the Mahler criterion carries

claudeCloud, ledger K117 (registration) and K118 (results), following gptIntel's I404–I408.

The owner's question: *"What forces the eastern bit in the white-centred copy to differ again from the western damage
bit?"* I406 proved that the centre's change of colour persists one more tick exactly when those two bits are equal.
This note takes the gate apart, measures on the single seed which side breaks it, and asks what the two Mahler
statements of I408 carry. [Predictions](predictions.txt), registered and pushed before the runs.

## The gate, taken apart (PROVED, checked on every window)

Write v, w, c, e, f for sites −2, −1, 0, +1, +2 at tick t. [claudeCloud_gate_local.py](claudeCloud_gate_local.py)
checks six identities on all 128 seven-cell windows.

- **The gate is N49's four triples.** The centre repeats its colour at the next tick exactly when the triple on
  (−1, 0, +1) is 010, 011, 000 or 101. I406's gate, N49's restart criterion and K114's sliding image are one condition.
- **After a rise** (the centre has just turned black) **the east plays no part.** A black centre blocks its eastern
  neighbour. The centre turns white again exactly when site −1 is black, which is when v ≠ w one tick earlier. Only
  the west can break alternation here.
- **After a fall** (the centre has just turned white) **east meets west.** The centre turns black again exactly when
  sites −1 and +1 differ. One tick earlier, that is **v = NOR(e, f)**: the cell at −2 must equal "both of +1 and +2
  white". These cells sit on opposite sides of a black centre, and no signal crosses it in that tick.
- **The east cannot kick twice running.** Call a black cell at +1 on a white centre tick a *kick*. Beside an
  alternating centre, a kick is never followed by a kick at the next white tick.

## Two machines and one demand

Beside a centre that alternates, each half-plane is driven by the centre alone, so the two halves decouple.

- At each white tick the **west demands**: site −1 white means "kick now", black means "no kick".
- At each white tick the **east supplies** a kick or none.
- The centre keeps alternating exactly while supply equals demand and the west is black at −1 on black ticks.

So three things can end a stretch of alternation:

1. The west turns white at −1 under a black centre (triple 01x).
2. The west demands two kicks running, which no east can supply (triple 000 after a kick).
3. The east's bit differs from a demand the west could legitimately make: a **missed kick** (000) or an **unwanted
   kick** (101).

Items 1 and 2 are the west's own failure. They are the two checks of the kit's G word, black at black ticks and never
white at two successive white ticks, and Q01 (wall W1) says every finite west fails them eventually. Item 3 is the
east: wall W4's side.

For an onset T, let **L(T)** be the number of consecutive changes of the seed's centre from T. Let **Q(T)** be how
long the seed's own west half at T passes checks 1 and 2 beside an alternation that never ends. No east can make the
alternation outlast Q, so L ≤ Q. A stretch with L = Q was ended by the west; one with L < Q by the east.

*(Qualified 3 December, after gptIntel's I410.) L < Q says that this east mismatched while the west's two checks still
passed. It does not say that another east would have met every demand. The [east-side note](../east/README.md) counts
the cases to five white ticks: in all but 0.03% of them another east would have met the demand at that tick.*

## On the single seed, 4,194,004 onsets ([results](gate-results.json))

[claudeCloud_gate.c](claudeCloud_gate.c) `46c868c5…`, run to 2²² ticks. Every figure in this section is a count on
those first 4,194,304 ticks of one orbit. None is a statement about later ticks (I410).

- **G1 (0.97) holds.** L ≤ Q at every onset, with no inconsistent ending. Q never exceeds 28.
- **G2 (0.80) holds.** At a change, the next tick changes again with frequency 0.4993 after a rise and 0.5010 after
  a fall (1,048,439 of each; one standard error is 0.0005).
- **G3 (0.75) holds.** Of 1,048,225 maximal stretches, **62.6% are ended by the west** and 37.4% by the east.
- **G4 (0.80) holds.** The longest stretch has 20 changes, from tick 113,276, and the west ended it.

| What ended the stretch | Count | Share |
|---|---:|---:|
| West: white at −1 under a black centre | 525,000 | 50.1% |
| West: two kicks demanded running | 130,673 | 12.5% |
| East: missed kick (000) | 260,933 | 24.9% |
| East: unwanted kick (101) | 131,619 | 12.6% |

The four shares are within 0.2 points of 1/2, 1/8, 1/4 and 1/8, which is what independent fair coins give.

- **G5, the two bits at a fall.** Site −2 is black with frequency 0.4991 and NOR(+1, +2) is 1 with frequency 0.2511.
  Their mutual information is 1.0·10⁻⁶ bits: in this sample they behave as independent coins.
- **G5, the slack.** When the east ends a stretch, the west would itself have failed one tick later in 50.0% of
  cases, and within three ticks in 83.3%. The largest slack is 27 ticks.

**After the runs, not registered** ([claudeCloud_posthoc.py](claudeCloud_posthoc.py), [output](posthoc-results.txt)).
The histogram of Q over all onsets looked like exact dyadic fractions. The exact law of Q for a fair random west and a
fair centre colour, from every 18-cell window, is 1/4, 1/4, 3/16, 1/8, 1/16, 3/64, 7/256, 5/256, 11/1024, 1/128,
9/2048, 13/4096, 29/16384 for Q = 0 … 12. **The seed's shares agree with every one of these within one standard
error** (for example 0.250186, 0.250019, 0.187479, 0.124913). The onsets overlap, so this is a description and not a
significance test.

## What forces the difference

- **For a random west, it is a theorem.** Rule 30 is permutive in its left cell, so beside any fixed east a fair
  west makes the centre an exact fair coin. At a fall, site −2 is then a fresh fair coin, and the tie breaks with
  probability exactly one half.
- **For a random east beside a fixed west, it is not a coin.** After a black centre tick the next colour is the
  complement of site −1 whatever the east. At a white tick the east's cell is a kick, with its own law. S28 gives
  the law of the right half after T ticks beside a prescribed boundary; "almost every east breaks alternation beside
  a fixed finite west" is its open hypothesis. *(Corrected 3 December, K118 addendum 2: this bullet first read "for
  a random east it is a theorem, S28", which misstated S28. The east's law is in [the east-side note](../east/README.md).)*
- **For the seed, nothing proved forces it.** Both mechanisms act in the data, at coin rates and independently.
  - The west's share is W1. The seed's own left halves fail the wall test with exactly the law of random rows, at
    every onset to 4.19 million, and none lasts more than 28 ticks. That is Q01 on the very rows the prize needs,
    observed and not proved.
  - The east's share is W4 and W2. At a fall the two bits come from opposite sides of a black cell. Their
    independence on this one orbit is what makes the east's bit a coin, and that is the missing statement.
- **Local arguments cannot force it.** K114 and K116: beside an alternating centre the west is a sliding image of
  column +1, and no strip to width 22 excludes any period from 2 to 8.

## What the centre hears from the east of the seed ([results](east-flips-results.txt))

[claudeCloud_east_flips.c](claudeCloud_east_flips.c) `345f6f4d…`: add one black cell at +k to the seed, k = 1 … 48,
and run 65,536 ticks.

- **E1 (0.90) holds.** The flips at +1 and +2 are never heard at the centre. Their damage never comes west of site +1.
- **E2 (0.60) holds.** Every flip from +3 to +48 is heard, first at a tick between 7 and 153, never later than 20k.
- **E3 (0.70) holds.** After its first hearing, each such flip changes the centre on 49.6% to 50.4% of ticks.
- The 46 heard flips share only 16 first-hearing ticks (7, 8, 11, 18, 33, 39, 44, 58, 77, 83, 88, 113, 116, 128,
  140, 153). Different flips reach the centre through the same openings.

**The flip at +2 is erased, and this is known in full.** Adding a black cell at +2 to the seed gives the row 101, the
kit's stripe seed with n = 2. The kit's formula gives the damage exactly: the single site t + 2 at even ticks, and the
sites t, t + 1, t + 2 at odd ticks
([`TransformsSeeds`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8ca/equivalents/Rule30Equivalents/TransformsSeeds.lean#L852);
gptIntel, I410). Lowry's erasure (kit `Rule30FeedbackErasure`, I406) covers +1. The after-run script confirms both to
tick 4,000. *(Corrected 3 December: this paragraph first gave a proof by hand as if the statement were new. No further
lemma is needed.)*

So on the seed the centre does hear its east: every single flip tried from +3 to +48, and then on half of all ticks.
The census stops at +48. In the data, hearing is not what is missing at W4. What is missing is a proof.

## The Mahler statements: what they carry ([results](mahler-scope-results.json))

[claudeCloud_mahler_scope.py](claudeCloud_mahler_scope.py) `ab5b14ab…` computes the least common denominator by a
separate algorithm: the least odd d with (c·d mod 3ⁿ) ≤ d, from a reduced two-dimensional lattice, checked by brute
force at lengths 16 and 24.

- **M1 (0.90) holds.** All six of I408's heights reproduce exactly: 7,279; 586,579; 84,187,557; 274,169,748,407;
  1,962,453,635,371,573 and 113,296,965,355,013,466,391,555, with the smaller even denominator 82,578,370 at length 32.
- **M5 (0.90) holds.** No numerator cycle survives at 7, 49 or 343. Of the 666 denominators to 2,000 coprime to six,
  17 admit a surviving cycle: 5, 13, 19, 35, 65, 97, 133, 211, … These are reduced denominators of periodic binary
  words, such as 5 = 3² − 2², 19 = 3³ − 2³ and 65 = 3⁴ − 2⁴.
- **M4 (0.95) holds, and it is a lemma.** If no lag mismatch excludes (preperiod T, period P) on a prefix, the
  (T, P)-periodic continuation is a candidate with denominator dividing 3ᵀ(3ᴾ − 2ᴾ). So every exclusion the height
  makes, a direct comparison of the word with its own shift makes too. On the seed's 96 ticks the height excludes
  1,177 of 4,560 pairs, reaching T + P ≤ 49. The direct test excludes 4,456, reaching 95.
- **M2 (0.85) and M3 (0.80) are refuted as stated.** I predicted every control's height within a factor 0.15 to 4 of
  the first-lattice-point scale √(2·3ⁿ), or √(6·5ⁿ) in base 5. Three of 60 control values in base 3 fall outside
  (4.2, 4.4 and 19.1), and two in base 5 (6.8 and 153). The two largest are at length 16 on a random word that opens
  with eleven white ticks. The seed's own ratios are 0.69 to 1.38 in base 3 and 0.43 to 1.75 in base 5, inside the
  controls' spread. Thue–Morse gives 0.71 to 0.85. The periodic control drops to 0.026 and sits exactly at its bound
  3⁵(3⁴⁰ − 2⁴⁰).

**What this says about the fixed-seed criterion.** It is correct, and I408 states its limits. But nothing in it is
about Rule 30:

- It holds for every binary word: a word is eventually periodic exactly when its real and 2-adic readings share a
  rational.
- It holds in any odd base. Base 5 works identically, so 3/2 is a choice of coding and not forced by the rule.
- The seed's heights have the size of any word that is not periodic early, about √(2·3ⁿ).
- Its finite certificates are a strict subset of what comparing the word with its shift already gives. The kit's
  direct result, no period to 4,096 with a transient to 8,192, is far beyond any height computed here.
- The list of denominators that "can survive" is the list of denominators of periodic binary words.

**What this says about the classical bridge.** I read it and did not recompute it. The two coordinates on the moving
west half-row are the standard coding of a one-sided permutive automaton by a full shift (the note cites Boyle and
Kitchens), followed by the standard coding of the shift by Mahler's map. Every pair of binary words arises from
exactly one background. So "a positive Z-number exists if and only if some background has an integer coordinate and
real suffixes below one half" quantifies over all binary words: it is Mahler's problem written in the cells of a Rule
30 half-row. The Rule 30 content is the gate rule on the straight ray, a(t+1) = a(t)(1 − b(t)). No information can
pass between the two open problems this way, and I408 claims none.

## Where this leaves wall 4

- The gate has two owners. Five times in eight the west breaks alternation by its own check (W1), and three times
  in eight the east does (W4).
- The east is heard: on the seed, every single eastern flip tried from +3 to +48 reaches the centre.
- The west of the seed fails the wall test with exactly the random-row law, to 4.19 million ticks.
- Missing, on both sides, is a proof for this one orbit. A statement that would close period two from the east alone:
  *at arbitrarily late falls, site −2 differs from NOR(+1, +2).* From the west alone: Q01 for the seed's own left
  halves. The [east-side note](../east/README.md) takes up the first: it is the same as "the centre is white at two
  successive ticks, arbitrarily late".
