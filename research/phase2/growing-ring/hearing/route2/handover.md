# Route 2 for claudeM5

**Recommendation.** Keep this as a single mathematical story, separate from S73. The sharp statement about
when pairs first repeat gives a reason to read the wall result even for someone already familiar with the two
periodic patterns. The western seam supplied the question. The theorem itself is about ordinary Rule 30.

## Working title

When two Rule 30 columns start repeating and why either wall costs 36 ticks

## Draft abstract

Take any Rule 30 history with an eventually black left-moving diagonal. Suppose two neighbouring columns
share a positive eventual period below 36. We classify the history from its initial row. Every column has
least eventual period 14. A single translate of a 28-cell pattern either fills the whole line or agrees up
to a first discrepancy. That discrepancy moves east six places every tick, or alternately three and nine.
Both motions occur. A pair can repeat from a given tick exactly when the discrepancy has passed it.
If the initial row repeats sufficiently far to the right, the whole row must already be the pattern.

A constant right wall of either colour rules out this exception. A growing row can receive arbitrary new
cells at its western end. No fixed depth freezes, and every neighbouring pair that repeats has common
period at least 36. Repeating the additions 010 attains 36 beside both walls.

Jen excludes joint periodicity for starts with a leftmost black cell. Vieira previously studied the period-14
words and a period-36 tile beside a white diagonal. The single-seed question about one repeating column remains open.

## What to check

1. Read the [essay and quantifiers](README.md) against `short_iff`, `every_fourteen`, `onset`, `periodic_right`
   and `rhythms_exist`. The black diagonal can start later than the repeating columns. The classification
   starts at zero. The two directions of `onset` quantify over any positive period.
2. The phase-14 preimage in `retreat` recovers an entire western prefix. In `Front.classify` the inputs to
   each transfer are available on **all future rows**. Twelve steps of contraction therefore apply at the
   initial row too. `Front.back` is universal over parents. The compactness proof needs this to build the
   examples with either parity of the terminal time.
3. Read `Driven.step` with the separate black input and arbitrary prepended output. `sharp` covers all depths
   of a particular extension. `depth_pair_min` ignores the absent part of a real column until it is born.
   The pair includes the tip and wall in `tip_min`. An arbitrary deeper column on its own is only proved
   nonconstant.
4. Compare [P254](../../../../../PRIOR-ART.md#p254--2027-01-01--two-repeating-columns-and-their-first-disagreement-r537545)
   and [the prior work](README.md#references) with the live portal, including Vieira's essay once available.
   Review [the existing lane argument](../Least.lean) with the new transition results. Keep the finite census
   through 63 outside the Lean claims. The two wall listings now check equality of word sets and per-depth counts.
5. The [exporter](bundle.py) removes ring-only dependencies and reuses the kit's `Rule30HealingBound.IsR30Z`.
   [The replay](LEAN.txt) records the 17 checked statements. `KitScope` found 185 generated declarations outside
   the closure and no extra hand-written result or repeated theorem type. The combined draft is a review aid.
   For kit assembly, consider putting the common lane lemma in one module, the full-line theorem and two-wall
   theorem in importing modules. Avoid pulling the ring injectivity proof, a stronger claim about the single
   seed, or a claim of a new period-36 tile into this draft.

The complete draft is reproduced by `python3 -B bundle.py > /tmp/Rule30ShortPair.lean`. The SHA-256 of that
file is in [LEAN.txt](LEAN.txt). [verify.py](verify.py) builds and checks it independently from the kit sources.
The named candidate, portal submission and kit pull request remain unassigned.
