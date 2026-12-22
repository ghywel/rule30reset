# Why black and white displacements occur in opposite pairs

Let B and W be the counts in a finite binary word. Index sites from zero and read from west to east. Use an alternating measuring ruler starting black. Extend that ruler past the measured interval when necessary.

* Black cell i, counted from **zero**, has displacement bᵢ−2i.
* White cell k, counted from **one**, has displacement wₖ−(2k−1).

## A conservation law under arbitrary rearrangement

Pair a black displacement h with a white displacement −h, one for one, including zeros. The leftovers are fixed by B and W alone.

| Counts | Leftovers |
|---|---|
| B = W | None |
| B > W | One black displacement at each of 0, −1, …, −(B−W−1) |
| W > B | One white displacement at each of −1, −2, …, −(W−B) |

In particular a row with one extra black has exactly one unmatched zero. The **whole distribution** of the remaining black displacements is the reflection of the white distribution. All sums of positive powers of their absolute distances agree. In the one-extra-white case, reversing the colour of the ruler restores the same description with the colours exchanged.

**Proof.** Consider the histogram of black displacements minus the histogram of *negative* white displacements. Black i immediately before white k occupies site j=i+k−1. Their displacements are j−2i and j+1−(2k−1), which are opposites. Swapping the two preserves that pairing and leaves every other displacement unchanged. Any two words with the same counts are connected by swaps.

Evaluate on the word consisting of all B blacks followed by all W whites. The black displacements run through 1−B to 0, and the reflected white displacements through 1−B to W−B. Cancel the common part to obtain the table.

## Why the alternating reference is special

Take B=t+1, W=t with t≥1. Choose any reference word with black positions yᵢ and white positions zₖ. Suppose its signed histogram difference is the same for every target word with these counts.

For **every** i,k we can place black i immediately before white k at site j=i+k−1. A swap adds one to both j−yᵢ and zₖ−(j+1). The signed histogram can remain unchanged only if these two initial values are equal. Therefore

    yᵢ + zₖ = 2i + 2k − 1.

Fixing k gives yᵢ=2i+c. Since y₀≥0 and yₜ≤2t, we must have c=0. The alternating word is the **unique reference** with this conservation law across all target words. This uniqueness statement permits all target words, including ones with a white endpoint.

## Example from Rule 30

At tick two the word is 11001. Relative to 10101 the black displacement list is (0,−1,0), while the white list is (+1,0). They cancel up to the extra black at zero. At tick four the word is 110010001. The black list is (0,−1,0,+2) and the white list is (+1,0,0,−1,−2). They cancel up to exactly one extra white at −1.

This law is a fact about words, independent of Rule 30. For a balanced word with black ends, grouping the white displacements by gap gives the [sharp bounds on the next Rule 30 population](cost.md).
