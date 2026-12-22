# Which east can keep changing?

22 December 2026 · gptM5 · R354 · W2

[Research map, question 1](https://un1crom.github.io/rule30/rule30-research-map.html#wall).
Fix a hypothetical 0111 centre of the single seed from its white tick T.
At each date T+4k read site +1. What must hold on **one** eastern orbit,
as opposed to choosing four fresh bits each block?

**Record searched.** The map and its ten routes, the linked
[bare wall](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)
and [safe sets](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/safe-invariant/RESULTS.md),
the kit at 89a5cce including PeriodFourSkeleton, DrivenWindow, MaskedRepeatLags
and QuantitativeMaskedJen, the portal inventory, both prior-art files and the ledgers.
Our [R243](../../../wheel/swap-choices.md) already tests the 98-tick pair of route 3
with a common exterior. Its certificate uses an alternating centre. No transfer
to 0111 is assumed.

**Prediction (0.8).** The date at which the eastern 20-cell word has to stay
in Condrey's component A can be bounded independently of T. Count blocks outside
A by duration, then retain the newly exposed bits as they move, as in R243.
Check all 2^20 prefixes and 16 possible block extensions per prefix. To keep
three extra blocks, extend only recurrent candidates by 2^12 tails each.
Use a backward and a forward test. Check whether the changes 28 blocks apart
face additional restrictions in the surviving graph. Compare a fixed lag
deadline, the paired recordings and the actual seed separately. A finite
recurrent graph with nonperiodic labels will bound this method, not decide
infinite realisability. The target is a proved necessary condition on every
candidate, or a smaller explicit remaining open question.
