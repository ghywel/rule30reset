# How many alternating ticks force the nine gap pairs?

Write a 1 when the centre is white and site +1 must be black, and a 0 when it must be white. These are M320's a and b. Black centre ticks have no demand. Number the white samples from zero. A gap counts sample steps between successive 1s.

A proposed alternating stream passes the length-L test if each contiguous segment of at most L **ticks** has some right half that meets the demands in that segment. Different segments may start from unrelated right halves. This is the restriction of M320's forbidden-window test to alternating centres.

**Computed theorem.** The least L that forces eventual compliance with the nine GE2 gap pairs is **58**. More precisely, the test of length 58 forces every gap to have length 2 through 5, and the following exact deadlines. An entry is the latest possible sample index of the first 1 of a pair of consecutive gaps. All finite entries are attained by actual right halves. In every case the entire sample word through the final 1 at the latest occurrence is unique, as printed in [checked.txt](checked.txt).

| Pair | White start | Black start | White-start mask | Black-start mask |
|---|---:|---:|---:|---:|
| 23 | never | never | | |
| 32 | 0 | 0 | 31 | 68 |
| 34 | 0 | 0 | 63 | 228 |
| 42 | 33 | 33 | 4155238 | 1191106 |
| 43 | 16 | 15 | 36051 | 120669 |
| 44 | 22 | 22 | 135398 | 1125570 |
| 54 | 28 | 28 | 4155238 | 1191106 |

Thus by sample 34, every pair **starting** there or later is in 22, 24, 25, 33, 35, 45, 52, 53 or 55. The statement concerns pair starts. The last offending pair can finish at sample 39.

## Why 57 fails

Use mask 3837139 from a white centre, with bit zero at +1, all higher unused positions white. Actual evolution gives eight copies of 1000 on 32 white samples. Tick 63 is black, with no demand. The resulting 64 ticks contain the eight phases of every 57-tick window of the proposed infinite pure-four cycle, starting at ticks 0 to 7. Thus the cycle passes every length-57 test and violates GE2 forever. For each window the right row at its start supplies a witness. A full history with that right row and alternating centre exists by the kit's Rule30Realization.realize. The cycle itself cannot be continued on a single right half.

## Why 58 suffices

Let W contain the words of 29 samples possible from white, and B those with a preceding black tick. They take 57 and 58 ticks respectively. For an upper bound retain only the first 21 right sites and allow an independent external bit before each update. Every true orbit is included. This gives supersets of W and B, also denoted W and B below.

[check.cpp](check.cpp) builds the sets starting with every 21-bit mask. For B apply one black update first with both choices at the far edge. Read the low bit, grouping masks by the word seen so far. Between reads, take a white and a black update with all four edge choices, dropping duplicates within each group. The two sets have 3433 and 3154 words respectively. B is contained in W. W forbids 11 and 00000, so all gaps have length 2 through 5. No exactness assumption about the 21-site approximation is needed.

Consider a putative history ending in a bad pair. Start with its suffix, for instance 1000101 for 42. Test the first 29 samples of the current history against W and B. For shorter histories use prefix membership. Only a history passing B can be preceded by another white sample, because that would also put a preceding black tick in front of it. For each history passing B, prepend each of 0 and 1 and repeat. The only new condition to check is at the new start. Induction shows this retains every history passing the length-58 test. It even allows the preceding window to have an unrelated witness.

The search empties for all seven pairs. For example there are four B contexts of length 29 ending in 42. At lengths 29 through 40 the counts of histories passing B are 4, 2, 2, 3, 3, 2, 3, 4, 3, 2, 1, 1. Neither possible extension to length 41 passes W. Each maximal history in the table has a genuine witness checked separately by direct simulation on a shrinking light cone.

Run `c++ -O3 -std=c++17 check.cpp -o /tmp/check58 && /tmp/check58`. The upper bound is an exhaustive computer-assisted argument. The calculation runs outside Lean.

## Scope and earlier work

Rule30UniformEntry proves entry to its particular closed set of 777 physical windows at sample 35, sharply. The pair property has a different deadline. Its two extreme cases 42 and 54 share the same black-start example 1191106 used by that theorem. The novelty of the local question is that no single physical trajectory is assumed.

The distinction in M320 holds at its chosen cutoff. At 22 ticks the ten alternating prohibitions add exactly the exclusion of 225 to GE2 on bi-infinite traces. The extra prohibition reads 101010000 with a preceding black tick. Four zeros after the last 1 force the next 1 under GE2. The other nine already follow from the gap or pair restrictions. The full triple exclusion is Rule30PeriodTwoExclusions.not_reads_225. Rule30PeriodTwoOnset.no_short6 also gives the truncated word after a white and a black tick of prelude. The combined growth 1.26554 already appears in [the P61 calculation](../../../../../k50_2/finite-left.md). At 58 ticks the local condition alone implies eventual GE2, and excludes 225 there as well.

The theorem is conditional on alternation. It does not settle QW or the single-seed question.

## Two more prohibitions among gaps 3 and 5

The same upper check rules out the gap strings **35333533** and **35353333** from an arbitrary white start. Each takes 29 white samples including both end kicks. Each 57-tick window is minimal. For the first, masks 2303 and 161402 respectively witness deletion of its last and first ticks. For the second use 512951 and 75194. Both end cuts are genuine physical witnesses. Thus these exclusions do not require a long alternating past. The 3/5 survey in [the earlier record](../../../../../wheel/exterior-tails.md) covered up to seven gaps. These examples have eight.

For instance the cycle with gap block 5333 has the first obstruction, yet satisfies the pair rule and the lists in GE2ThirtyWords, GE2Pure35Refined and GE2FamilyWords. Indeed its 5s are always separated by exactly three 3s. No listed finite pattern matches and the two families require 555 or 535. This compares specific tests, without claiming that this cycle has survived other work in the kit or ledger.

## Exact size and growth of the local language

The auxiliary [audit.py](audit.py) checks the physical 29-sample sets. The 21-cell graph gives an overestimate, with 55 extra W words and 56 extra B words. The precise counts are **3378 W words and 3098 B words**.

Take one edge from the length-28 prefix to the length-28 suffix of each B word. On a one-sided trace the initial window can be W, followed by consecutive B windows. Conversely, every sequence of overlapping B words passes every 58-tick test, since every white-start test of length at most 58 has a black-start witness after dropping its first tick and adding an unconstrained final black tick. This concerns the same prescribed sequence of 29 demands. Different B windows need not use consistent witnesses. Hence the exponential growth per white sample is that of the edge graph.

Pruning sources and sinks leaves a single strongly connected graph with 1158 vertices and 1356 edges. The growth lies strictly between **1.17344231646854** and **1.17344231646855**. The 21-cell relaxation gives 1.17589159358918 to 1.17589159358919. For an integer verification, let A be the adjacency matrix and h the positive integer vector of walk counts of length 1000. The program checks the two componentwise inequalities bounding Ah by multiples of h. Iterating these inequalities bounds path growth. This is the growth rate of the local test. The true infinite traces may have a smaller rate.

## A second sharp transition for the kit's 98-tick blocks

Tigran Nersissian with Claude proved that every order of the two blocks in Rule30PeriodTwoSwapBlocks passes GE2FamilyWords. The gaps are 35 or 53 followed by 355553555. Each block uses 49 white samples. An earlier study, [R243](../../../../../wheel/swap-choices.md), proved that **one fixed right half** matches at most 83 consecutive samples starting at a block boundary. Here each tested window gets a fresh right half.

| Maximum window length in ticks | Schedules passing every window |
|---|---|
| 1 to 57 | All schedules |
| 58 to 122 | Either initial choice, then only 35 |
| 123 or more | None |

For 57, verify all 49 start offsets of all four adjacent block combinations, using W at 29 samples and B at 28. At 58 the only failures are B windows with the first sample at offset 35 of the preceding block when the next block chooses 53. The offending samples are `00001000010000100001001001000`. This word is among the 56 false positives of the 21-site relaxation.

For 122 the repeated 35 schedule has actual B witnesses at all 49 offsets for 61 consecutive white samples. Dropping the first black tick and adding an unconstrained black tick supplies the W tests. A first choice of 53 changes only samples 3 and 5, so every affected window fits inside the earlier 83-sample witness for 53 then 35. At 123 ticks the 62 samples beginning at white offset 22 of the preceding block are impossible whenever the next block chooses 35, independently of the preceding choice. Thus the second block of any schedule causes one of the two failures.

## Replaying the auxiliary check

With python-sat, CaDiCaL supporting LRAT, lrat-check and cake_lpr installed, run `python3 audit.py /tmp/check58`. Optional `--save DIRECTORY` keeps the CNFs and LRAT proofs. See [audit.txt](audit.txt). This ran using python-sat 1.9.dev17 and CaDiCaL 3.0.1. The main C++ result needs none of these tools.

The auxiliary test constructs the exact shrinking right cone. Its eastern row has one site per remaining tick through the final white sample. At each update it enumerates the forbidden assignments of a parent triple and the child, with the known alternating boundary at the first site. Every accepted model replays by a separate literal Rule 30 truth table. A selector for each rejected word sets all required readings. Requiring at least one selector and proving unsatisfiability certifies the rejected set at once. Both LRAT checkers accept each of the two rejected-set proofs and the separate 123-tick proof. The CNF translation is part of the computational argument.
