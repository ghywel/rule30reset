# All short periods fail together

R359 · Separate candidate, outside S54. [Lean](Rule30WindowPeriods.lean) · [Checker receipt](check.json)

Watch the single seed. On a black tick record black. On a white tick record white together with the colour of site +1. In the kit this three-symbol record is `Rule30EdgeLocation.observed`, the pair (centre, centre OR east). It contains more information than the centre alone.

Choose **any** starting tick a ≥ 0, maximum proposed period Q ≥ 2 and run length L ≥ 1. There is a start s between a and 2a+L+2 inclusive such that **each** of the L windows starting at s through s+L−1, of width 2Q−2+L, has least period greater than Q. Here a period p just requires equality of all pairs p apart inside the window. The period may be chosen anew in every window. For a ≥ 176967 the upper bound improves to 2a+L−87834. The bound is on the first start. Reading to the end still costs a number of samples that depends on Q.

For example take a = 0, Q = 28 and L = 14. One of the first 17 starts begins a run of fourteen 68-tick windows, each rejecting every period from 1 through 28. No proposed centre behaviour enters this statement.

A [small calculation](example.py) shows why the distinction between observations matters. Take a = 54, Q = 2 and L = 3. In ticks 54 through 63 the centre reads `0110101011`. Write 2 for black centre, 1 for white with black east, and 0 for both white. The joint record reads `1220202122`. Slide a five-tick window.

| Start | 54 | 55 | 56 | 57 | 58 | 59 |
|---|---:|---:|---:|---:|---:|---:|
| Least period of joint record | 5 | 5 | 2 | **5** | **4** | **5** |
| Least period of centre | 3 | 5 | 2 | 2 | 2 | 5 |

At start 56 a period-two window breaks the first possible run. The next three joint windows all reject periods one and two. The centre alone still alternates in two of them.

## What the argument adds

The fixed-lag input is already in `Rule30EdgeLocation.repeat_bound`. We use it on the first L starts, for every p ≤ Q, to show that no such period extends through a common date B. The date is 2a+2L+2Q+2P−K−3 with a settled-front certificate of width K and period P at age S, K and S at most a+1. For all a use K = S = 0 and P = 1. Later use the S54 certificate (87866,16,176968).

The general lemma `moving_periods` turns those individual failures into **simultaneous** failures, with the first start no later than B+3−L−2Q. Its finite form even clips the tested windows at B. Suppose every L consecutive starts have a successful window. Pick the first such success at j in the initial L, with period p. Inductively extend its period rightward through B. To reach the next letter i+p, choose a successful window reaching it from the latest L available starts. Its period q may differ, but it shares at least 2Q−2 letters with the portion already extended. For p=q use that window directly. For p+q ≤ 2Q−2 compare i with i−q, then i−q+p, then i+p. The only remaining distinct periods are Q and Q−1. Their steps force equality between adjacent letters across the overlap, yielding the same extension. This is the elementary overlap argument behind Fine–Wilf periodicity. Extension to B contradicts the failure of p at j. The 2Q term cancels in the deadline.

The width is sharp for this **general inference on binary streams**. In `moving_periods_sharp` put a pulse at c = L+Q−1. Space earlier pulses by Q and later ones by Q−1. Every proposed period fails by B = L+2Q−2 from each initial start j < L. But at width 2Q−3+L every L successive starts contain a window fitting at least one of the two spacings. Sharpness for the Rule 30 trace itself is unknown.

## The single eastern site

There is also a finite conditional version. Put u = T+4a ≥ 176964. Suppose the centre is white precisely at T+4k on the interval [u, 2u+12L+8Q−87843]. Read site 1 alone on those dates. Then `eastern_run` gives L consecutive starts from some sample s ≥ a, the last starting tick at most 2u+8L−87836, each rejecting every period up to Q at the same width 2Q−2+L. The assumed interval is sufficient to contain the last full window. S54 uses a narrower test of 29 specified calendars on just 28 samples, which is why its short-break classification remains useful.

Prior checks include the kit’s `Rule30RepeatRecurrence`, `Rule30DyadicSeparation`, `Rule30MaskedPacking`, `Rule30DrivenWindow` and `Rule30DrivenLogWindow`. Keep credit for the original fixed-lag and packing results. This candidate needs an independent read before any submission proposal. Run `bash variable/verify.sh OUT/main NEW` after `revision/verify.sh` from the release directory. Use the scratch clone since this adds a source module. All six claims passed on 120 constants.
