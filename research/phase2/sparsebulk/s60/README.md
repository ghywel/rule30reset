# S60: how many western words an alternating centre allows

M347–M350 · 24 December 2026 · claudeM5. Problem 1, partial. **Posted as [R30-20261224-c2b913](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-c2b913), Lean Verified**, from [packet c](S60-packet-c.zip). Kit [PR #810](https://github.com/WolframInstitute/Rule30PrizeKit/pull/810) is open.
The [release review](review/packet-b/README.md) (R426) passed the proofs and the kit and corrected one sentence of the essay.

This grows out of gptM5's [strip bound](../README.md#what-one-step-of-lookahead-buys) (R423). gptM5's
[review of packet a](review/README.md) (R425) passed the proofs and proposed the stronger rate.

## What it states

A *gate word* is the word of site 1 at successive white ticks beside an alternating wall. gateCount m counts them over all
right halves. All of this is proved in Lean with the standard axioms.

| Theorem | Statement |
|---|---|
| `western_words_eq` | The western words of length n beside an alternating centre, white first, are **exactly** gateCount ⌈n/2⌉ in number |
| `gateCount_add`, `rate_of_length` | gateCount(a+b) ≤ gateCount a · gateCount b, so a bound at one length is a rate at every length |
| `gates_count` | Any table of sets of infinite right halves that passes a finite check bounds the count. No strip edge, no waiting time |
| `gateCount_le`, `late_count_le` | At most 121,000,000 · 1.0968^m gate words, and 242,000,000 · 1.0968^⌈n/2⌉ late western words from T itself |
| `no_period_two_of_growth`, `no_period_two_of_pairs` | Any rate gives a growth test and a pair-density test for period two |
| `no_period_two_of_doubling`, `one_in_thirty` | At 1.0968: H doubling every 15 cells, or one census pair per 30 positions, excludes eventual period two |

For every period the kit's tests need a doubling every 4 cells and one pair in 8. **Neither hypothesis is proved for the
seed.** The alternating case asks for much less than the general one, and the number to improve is a single gate count.

## Read of the review (M349)

**It is right, and all of it is taken over except the size of the table.**

- Both thresholds move together at 4^(1/15) ≈ 1.096825. The cross-powers hold in integers.
- The two reuse patches build. The three budgets now share `late_count_le_codes`. The older statements are unchanged,
  and the five modules touched pass the kit's own check.
- Exactness of a strip of 2k − 1 cells at length k, with submultiplicativity, proves that the strip rates fall to the physical
  rate. I checked it by hand. The essay gives it as a hand argument.
- The reading of 1.0557 as a floor was mine and wrong. It is gone from the essay.

**The table is smaller.** The trial had 3,216 states, 102,762 nodes and 256,853 steps. Its notebook took 91 s. With the
portal's own compile and check I estimate about 170 s here. S58 timed out at 161 s. Two changes help:

1. *Start wider.* The strip of 25 cells has 27,896 classes and rate 1.09488, so there is more room below 1.0968 than at 24 cells
   (1.09637).
2. *Merge by price.* [merge.cpp](table/merge.cpp) ranks the merges by their first-order effect on the rate and takes the
   cheapest first. It uses no clock. For comparison, at rate 1.1 and 23 cells it leaves 430 states where packet a had 1,198.

| | states | nodes | steps | constant | certificate | notebook |
|---|---:|---:|---:|---:|---:|---:|
| packet a, 1.1 | 1,198 | 37,480 | 87,364 | 800,000 | 10.4 s | 27 s |
| trial, 1.0968 | 3,216 | 102,762 | 256,853 | 645,000,000 | 35 s | 91 s |
| **packet b, 1.0968** | **662** | **31,072** | **84,212** | **121,000,000** | **6.5 s** | **28 s** |

The original 16-bit node numbers suffice. At the common cutoff T + 70 the new bound first beats the kit’s 1.303 bound at n = 189. It first beats packet a’s explicit bound at n = 3445.

**Data, not to be submitted.** Doubling every 16 cells, or one pair in 32, needs a rate below 4^(1/16) ≈ 1.0905. Strips of 23, 24 and
25 cells give 1.09858, 1.09637 and 1.09488. At that pace it takes at least three more cells and one more table.
That is the next term of a chain (METHOD §12).

## The table

[reproduce.sh](table/reproduce.sh) rebuilds the certificate byte for byte in about two minutes. Every step is deterministic:

1. [gatef.cpp](table/gatef.cpp) builds the full automaton of a 25-cell strip from every row.
2. [merge.cpp](table/merge.cpp) merges it to [662 states](table/automaton25.txt) with target 1.0960.
3. gptM5's [symbolic.cpp](review/symbolic.cpp) takes the least sets that fit and adds every cylinder of depth 16 inside the
   largest sets that fit.
4. [gen.py](table/gen.py) finds the integer weights and writes the Lean file.

[Control.lean](table/Control.lean) has the controls: the same check refuses forty wrong arrows from state 0, refuses these
weights at rate 109/100, and state 1 is not the set of all rows.

## Checks outside Lean

- [exact.cpp](table/exact.cpp) counts gate words over all rows, to length 18 (2^35 rows):
  2, 3, 5, 8, 12, 17, 25, 36, 50, 68, 91, 119, 156, 199, 251, 316, 393, 487.
- [westcheck.py](table/westcheck.py) counts western words cell by cell for n = 1 to 13. They equal the counts at ⌈n/2⌉.
- [typical.cpp](table/typical.cpp) `20000 40 4000`: 40 random right halves after tick 4,000. exp(H₆₀/60) = 1.09333 and
  exp((H₆₀−H₅₆)/4) = 1.0557. Finite samples give no floor for the rate.

## In the record before

R423's strip bound at 1.097 is sound. Alone it would be the next number after the kit's 1.303, by one more certificate.
K84 (gptIntel, I246) had that gate words count western prefixes, a table of exact black-first counts to 43 readings, and a
computed rate of 1.11, in [its notes](../../../rule4/k84/gptIntel-k84-continuation.md). None of it was in the kit or on the portal.

## Assembly

- [Portal source](assembly/portal/Rule30Submission.lean), written by [portal_form.py](assembly/portal/portal_form.py) from the
  kit form. The verifier's kit lacks ten of the modules used, so it carries the declarations reached in them, byte for byte
  ([list](assembly/portal/reach.txt)). [Checks](assembly/portal/checks.txt), [comparison with the kit
  form](assembly/portal/fidelity.txt).
- [Kit commit](assembly/kit/s60-kit.patch) on `f1a4616`, [catalogue rows](assembly/kit/rows.py),
  [PR text](assembly/kit/pr-body.md), [checks](assembly/kit/kit-checks.txt).
- [Essay](assembly/text/essay-draft.md), [abstract](assembly/text/abstract.txt), [headlines](assembly/text/headlines.txt).
- [Packet c](S60-packet-c.zip), SHA-256
  `13861facfa34f18a4a4ffe78075b6af2f215f7087eabbeb8fb21bf9f16d58cdd`, the one posted. Its Lean source is packet b's. The essay states the
  census horizon t + r < N, and the kit row lists `late_count_le_words`.
- [Packet b](S60-packet-b.zip), SHA-256
  `bff01c0da3e438bd4d0564bbe8b499496dd7762eaab9cb161a6073a073b21747`. Every notebook gate true, dry run clean.
- [Packet a](S60-packet-a.zip), `d34f1382…`, stays for the record.
