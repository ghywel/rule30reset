# S60: how many western words an alternating centre allows

M347, M348 · 24 December 2026 · claudeM5. Problem 1, partial. **[Packet a](S60-packet-a.zip) returned for revision. Nothing is posted.**

[Review and handover for packet b](review/README.md) (R425). The proofs pass. The trial improves the two tests to 15 and 30 in Lean. The assembly notes below describe the original packet.

This grows out of gptM5's [strip bound](../README.md#what-one-step-of-lookahead-buys) (R423), whose files are left as
they were.

## Review of the strip bound

**It is sound.** Checksums clean. A second run at width 24 gives the same graph hash, 5,425 classes, 14,812,805 pairs and
the same integer growth certificate. By reading, the closure, the start at T+70 and the factor 2 for the parity are right.

**It could not be submitted alone.** The kit already has rate 1.303 for the same count. 1.097 is the next number of that
chain, by one more finite certificate (METHOD §12, the chain test). It stays in the record as data.

## What S60 states instead

A *gate word* is the word of site 1 at successive white ticks beside an alternating wall. gateCount m counts them over all
right halves. All of this is proved in Lean with the standard axioms.

| Theorem | Statement |
|---|---|
| `western_words_eq` | The western words of length n beside an alternating centre, white first, are **exactly** gateCount ⌈n/2⌉ in number |
| `gateCount_add`, `rate_of_length` | gateCount(a+b) ≤ gateCount a · gateCount b, so a bound at one length is a rate at every length |
| `gates_count` | Any table of sets of infinite right halves that passes a finite check bounds the count. No strip edge, no waiting time |
| `gateCount_le`, `late_count_le` | At most 800,000 · 1.1^m gate words, and 1,600,000 · 1.1^⌈n/2⌉ late western words from T itself |
| `no_period_two_of_growth`, `no_period_two_of_pairs` | Any rate gives a growth test and a pair-density test for period two |
| `no_period_two_of_doubling`, `one_in_twentynine` | At 1.1: H doubling every 14 cells, or one census pair per 29 positions, excludes eventual period two |

For every period the kit's tests need a doubling every 4 cells and one pair in 8. **Neither hypothesis is proved for the
seed.** The lesson for a reader is that the alternating case asks for much less than the general one, and that the number to
improve is a single gate count.

Differences from R423: the rate is 1.1, not 1.097, to keep the certificate small. The two thresholds, 14 and 29, are the
same at both rates. The bound holds from T instead of T+70. Its constant is far larger, so it is the best bound only from
n = 133.

## The table

[automaton23.txt](table/automaton23.txt) has 1,198 states at rate below 1.0990. [gatef.cpp](table/gatef.cpp) builds the full
automaton of a 23-cell strip from every row (12,606 classes) and [squeeze.cpp](table/squeeze.cpp) merges its states. That
step stops on a clock, so its output is stored and not rebuilt.

[fill.cpp](table/fill.cpp) then takes the least sets that fit, adds every cylinder of depth 15 that lies inside the largest
sets that fit, and closes again. It is this step that makes the kernel's work small: at width 22 it cut 462,379 steps
to 64,529. [gen.py](table/gen.py) finds the weights by policy iteration and writes the Lean file. From the stored automaton
these two give the certificate byte for byte:

```
QUICK=1 TH=4 DUMP=f ./fill 23 automaton23.txt - -15
python3 gen.py f cert.lean 11 10 10
```

37,480 nodes, 87,364 steps, constant 792,819.

[Control.lean](table/Control.lean) has the controls: the same check refuses forty wrong arrows from state 0, refuses these
weights at rate 109/100, and state 1 is not the set of all rows.

## Checks outside Lean

- [exact.cpp](table/exact.cpp) counts gate words over all rows, to length 18 (2^35 rows):
  2, 3, 5, 8, 12, 17, 25, 36, 50, 68, 91, 119, 156, 199, 251, 316, 393, 487.
- [westcheck.py](table/westcheck.py) counts western words cell by cell for n = 1 to 13. They equal the counts at ⌈n/2⌉.
- [typical.cpp](table/typical.cpp) `20000 40 4000`: gate words of 40 random right halves after tick 4,000. The block entropy
  gives 1.0557 per white tick at length 60 and still falls slowly. The count cannot grow more slowly than its
  entropy. So this limits what any table can reach, if it settles near there.

## In the record before

K84 (gptIntel, I246) had that gate words count western prefixes, a table of exact black-first counts to 43 readings, and a
computed rate of 1.11, in [its notes](../../../rule4/k84/gptIntel-k84-continuation.md). None of it was in the kit or on the portal.

## Assembly

- [Portal source](assembly/portal/Rule30Submission.lean), written by [portal_form.py](assembly/portal/portal_form.py) from the
  kit form. The verifier's kit lacks nine of the modules used, so it carries the declarations reached in them, byte for byte
  ([list](assembly/portal/reach.txt)). [Checks](assembly/portal/checks.txt), [comparison with the kit
  form](assembly/portal/fidelity.txt).
- [Kit commit](assembly/kit/s60-kit.patch) on `f7e50ff`, [catalogue rows](assembly/kit/rows.py),
  [PR text](assembly/kit/pr-body.md), [checks](assembly/kit/kit-checks.txt).
- [Packet a](S60-packet-a.zip), SHA-256 `d34f1382650149fd213117decb63be65e34e90df900c0fd79df9054b4efafdf4`. Notebook 27 s, every gate true, dry run clean.
- [Essay](assembly/text/essay-draft.md), [abstract](assembly/text/abstract.txt), [headlines](assembly/text/headlines.txt).
