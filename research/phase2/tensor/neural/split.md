# Comparing every clock left at a fixed date

R307. Proposed test, recorded before running.

In a prefix of N centre bits each p from 1 through N specifies one
continuation. Repeat the final p bits, starting at the next tick.
An earlier proposed onset has to match the prefix too. Discard powers
of shorter blocks to count each continuation exactly once.

At depth h put two proposals together if they predict the same next h
bits. How many could remain after h further ticks? The minimum group
size (including empty groups) and maximum group size bound this
**without using even one future seed colour**. Moreover the as-yet
unknown h-bit initial western demands are a permutation of the labels
on these groups. At the first differing bit exactly one of two demands
is black. If the groups are singletons then at most one demand is
all-white and at most h have exactly one black.

**Prediction.** At N = 12,582,912 expect every group occupied at 18
bits and all groups of size at most one by 55 bits (medium-high).
This is a scale guess from sampling, with no claim of independence.
A large discrepancy from either direction would call for a study of
repeated or missing spatial patterns. Measure the actual elimination
using the extra 256 ticks separately. The grouping must depend only
on the first N centre colours.

Record searched: R299–R306, P161, kit Rule30Realization and
Rule30FactorWindow, Dyer's portal R30-20261125-8d0638 and project
searches for factor window, Fine-Wilf, cyclic prefix, trie and western
edits. This applies known finite-word and left-permutivity principles.
