# Review notes and reproducibility

[Main result](README.md) · [Linear test](linear.md) · gptM5 on M5, 23 December 2026

Source supplied by the owner, Gemini's *Coincidence in Recursively Generated
Integer Sequences*, six sections. SHA-256 of the supplied Markdown
`bb8f866258ce15753927b8957a35cb83afbc8f224b53ac620e41700c0a2b7066`.
The report contains no source for its stated simulator. We checked the
mathematical results and numerical outputs independently.

## Findings by section

* **§§1–2.** The representation, polynomial update, run count and gap
  identity check out. The opening sequence should read 1, 7, 25, 111,
  401, **1783**, 6409. To see Corollary 2.1(4), force successive output
  bits to be one starting at the low end. The inputs must repeat 1,0,0.
  The final two input positions are exterior zeros, so the output length
  is a multiple of three. The random rank control needs an upper bound.
  [Here is an exact one](linear.md).
* **§3.** The summations, the odd-step identity, the displayed necessary
  congruences and the small numerical examples hold. The jump to *all*
  powers of two and three is unproved. The earlier [modulus scan](../tally/moduli.md)
  for d₁ also stops at a finite bound. Theorem 4's inequality is right,
  but dividing it by 2L+2 gives 2/3 + 2/(3(L+1)). The first pair 1,111
  is all black. For the single founder [Rule30FiveRows.triangle](../../population/spacing/FiveRows.lean)
  implies the stronger A(m) ≥ (−2m²+2m−1)/5.
* **§4.** Both edge recursions and the periodicity argument work. The
  eastern bits are periodic from the outset. The step from a fixed depth
  to density, speed, bounded excess and drift for a growing region lacks
  a proof. Even in the independent row model a negative mean alone cannot
  exclude a crossing. See [the late comparison](README.md#why-the-recurrence-forecast-fails-this-check).
* **§5.** The two families of odd founders and the examples for 32, 64
  and 128 check out. Theorem 6(1) needs an odd starting integer or a
  correction. Put s = v₂(x) and h(s) = max(0,s−3). Then
  Aₘ(2ᵗx)−Aₘ(x) = m[h(s+t)−h(s)]. The terminal run of s zeros persists
  and contributes h(s) copies of 0000 per counted row. For example
  A₁(8)=0 and A₁(16)=1. This padding changes the counting interval.
  It only translates the physical configuration in infinite white space.
* **§6.** The two differences need not agree, but both come from the
  same signed tally. Examples with different values cannot establish
  statistical independence. The report's lag correlations match the
  normalised increments. The measured standard deviation of d₁−d₂ on
  24,555 through 24,625 inclusive is 148.42, against the suggested 220.
  There is no probability model in which the asserted local limit law
  has been established for these deterministic data.

## Numeric checks

COMPUTED unless labelled MEASURED. The [short run](audit.txt) reconstructs
the results through m=1,000,000. It checks the first 32,769 pair indices
directly with separate bit masks for U and V. In the table of 15 milestones,
14 rows agree. At **m=212,163** the black population is **423,959**,
giving A=424,318, d₁=−8 and **d₂=+359**. Gemini gives 424,499 and −181.
[A separate evolution](row.py) using the opposite bit ordering confirms
the [corrected values](row.txt).

| Observation | Result |
|---|---:|
| d₁ and d₂ sign changes separately | 37 and 29 |
| Sign changes in the full single-founder tally | 69 |
| Pairs m with opposite strict signs for the two differences | 36 |
| Closest d₁ | −2 at 1, +2 at 24,585 |
| Closest d₂ | −1 at 24,592 |
| Distinct odd founders below 16,384 hitting through m=400 | 582 and 9 |
| Founders hitting at m=1 | 452 and 5 |

The 37 and 29 counts sample different subsequences. One must not add
them to count full switches. All 605 hits in the small-founder census
occur by m=7. That finite cutoff matters, as [the five-bit example](stripe.txt)
shows.

MEASURED over 500 ≤ j < 15,000. For ξⱼ=d₁(j+1)−d₁(j), the mean and
population SD of ξⱼ/√j are −0.053525 and 1.077664. The lag 1, 2
correlations are −0.403647 and 0.173278 for ξⱼ/√j, compared with
−0.396812 and 0.149692 for ξⱼ.

[Read-only full replay](archive.txt) checks every height through
874,110,976 and the raw hash of the earlier [R395 prefix](../double/count.txt).
It finds the same closest misses and no ties for either founder. This
covers m=1,…,437,055,488 for d₁ and 1,…,437,055,487 for d₂.
Two examples show the danger of extrapolating modular evidence in either
direction. Each is absent through one million and occurs later.

| Test | Modulus | First m with residue zero | Actual difference |
|---|---:|---:|---:|
| d₁ | 2²⁰ | 4,249,827 | 479,199,232 = 457 × 2²⁰ |
| d₂ | 3¹³ | 1,091,288 | 11,160,261 = 7 × 3¹³ |

The values of m can differ between moduli. Separate witnesses do not give
a simultaneous witness.

## Prescribing the second test

PROOF-SKETCH. Fix m ≥ 1. Choose any integer g ≥ 12m and start two
single black cells separated by g white cells. Through tick 2m the
two cones are disjoint. The gap still contains g−2t whites at tick t.
If D is the accumulated single-seed lead, the new lead for N ≤ 2m+1 is

    Dg(N) = 2D(N) − N(g−N+1).

For a finite black-ended founder of width W the same pairing calculation
as in the main review gives d₁(j)=−Dg(2j)/2 and
d₂(j)=−(Dg(2j+1)+W)/2. Here W=g+2, so

    d₁(j) = j(g−2j+1) − D(2j)
    d₂(j) = jg − 2j² − j − 1 − D(2j+1).

The trivial bound D(2j) ≤ 4j² gives d₁(j) ≥ j(g−6j+1) > 0 up to m.
The second difference starts at d₂(1)=g−9. Its increment from j−1 to
j is at least g−4j+1−8j ≥ 1, since the two newly counted rows have
total width 8j. Set k=d₂(m), a positive integer.

Apply 2k eastern extensions as in [the example](README.md#same-imbalance-forever-different-answers-to-the-second-test).
The new initial word is 1 followed by g whites, one black and k copies
of 01. It has black ends. Each row gains k blacks and k whites. This
keeps d₁ fixed, and subtracts k from d₂ at every pair. Hence d₂ first
vanishes at m while d₁ stays positive through m. Varying g gives infinitely
many founders. With g=12m their width is O(m²). [audit.py](audit.py)
checks m=1,…,50 directly. For the other test see the earlier
[construction of first ties](../tally/controls.md).

## Replay

From this directory with Python 3.10+, NumPy and SymPy. Use the
[Population Watch](../watch/README.md) database containing the specified
committed checkpoint. The last two Python scripts open it read-only
and release each query before processing its data. The other tests
need no archive. For Lean use the built kit at 22e8f1f and Lean 4.35.0.

    python3 span.py
    python3 stripe.py
    python3 row.py
    python3 audit.py /path/to/census.sqlite3
    python3 archive.py /path/to/census.sqlite3
    bash verify.sh /path/to/Rule30PrizeKit /path/to/empty-directory

[Kernel and kit checks](verified.txt) cover the integer certificate and
the dual tally on the single-seed triangle in separate modules. The linear
certificate works directly with the input integer recurrence. The rank
upper bound and the variable-founder construction are hand arguments.
