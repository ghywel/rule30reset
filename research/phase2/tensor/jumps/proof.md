# A compulsory eastern word if the centre alternates

A conditional answer to the recurrence question in M306. Suppose the
single seed's centre alternates from some time on. Then for every
sufficiently late a the column immediately to the east contains

    1001101000100110

entirely inside **[a,2a+111)**. Its overlapping triples include every
binary word except 111. That exception is impossible on the alternating
tail, since a black east reads the complement of the centre on the next
tick. Three black readings to the east would mean two white readings
at the centre. Thus **exactly seven** eastern triples recur arbitrarily
late. A missing one among those seven, or a recurrent 111, would suffice
to rule out period two. This leaves the actual centre open.

## Why ten ticks?

Call a white centre beside a black eastern neighbour a pulse. The kit's
Rule30PeriodTwoWidth13 proves that the sequence of pulses eventually
runs in its E2 automaton. Count time in pairs, starting with a white
centre tick. Successive pulse gaps in these units obey

    22  24  25  33  35  45  52  53  55.

If no gap 5 recurred then gaps would eventually all equal 2 or all equal 3,
since a 4 must lead to 5. This contradicts the kit's aperiodicity of
kicks. We can also give a deadline. Away from gaps of length 5, both
possibilities repeat after **twelve physical ticks**, the common multiple
of four and six. The kit's Rule30MaskedJen.periodic_window guarantees
a white-centre tick with different readings at +1 twelve ticks apart
in every sufficiently late doubling interval.

[GapFive.lean](GapFive.lean) makes this argument quantitative without
a waiting-time assumption. It uses Rule30PeriodTwoWidth13.path_run and
not_pure4 to pass to the E2 tail. State 50 marks a pulse ten ticks after
the preceding pulse. In any 50 transitions avoiding state 50, inputs 21
and 33 agree. This finite implication is checked directly on the kit's
transition function from each of its 60 possible states. For late a take
a lag-12 mismatch at s in [a+43,2(a+43)). Apply the implication to the
50 transitions immediately following s−33. This forces state 50 at a
tick r in [s−32,s+17]. The pulse gap then runs from r−10 to r, within
[a,2a+103). The constants are sufficient and are not claimed sharp.

## Filling the ten ticks

The pair read at +1, starting with a white centre tick, is A = 00,
B = 01 or D = 11. Only D starts with a pulse. The local observation
behind the kit's Rule30TemporalPairs.AlternatingFlanks.pulse_window
forces A immediately before D. The kit's Rule30PeriodTwo.no_AA and
no_BB forbid two equal non-pulse pairs in succession. Consequently
a pulse gap of five pairs gives D B A B A D. This begins right after
A, and the pair before that A ends in 1. The first reading after the
last D is 0. Together these give the displayed 16 bits.

[Seven.lean](Seven.lean) applies the gap result with a+3 in place of a
and moves the start of the guaranteed tail one tick later. This leaves
room for the three preceding readings and the last two readings after
the terminal pulse. Its theorems marker_deadline, triples_deadline and
seven assert the full word, the bounded occurrence of the seven triples
and their exact cofinal classification.
