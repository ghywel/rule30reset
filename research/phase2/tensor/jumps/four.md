# The nine compulsory four-letter words and the one remaining question

[Four.lean](Four.lean) assumes eventual centre alternation. It gives
the exact recurrent four-letter vocabulary at column +1 in terms of
one remaining condition on the pulse gaps.

The marker supplies each of these nine distinct words in every
sufficiently late interval [a,2a+111).

    0001  0010  0011  0100  0110  1000  1001  1010  1101

Six others cannot recur. Three contain 111. For the rest use the
local fact that at a black eastern tick the next eastern bit is the
complement of the current centre.

* 1011 would force opposite centre colours two ticks apart.
* 0101 would start beside a white centre, violating Rule30PeriodTwo.no_BB.
* 0000 starting beside a white centre violates no_AA. Starting beside
  a black centre, the preceding eastern bit must be white too, giving
  the same violation one tick earlier.

Only **1100** remains. Its first 11 starts beside a white centre and is
therefore a pulse. Group eastern readings into pairs starting beside
white centres and use A = 00, B = 01 and D = 11 as before. Just before
the next D there must be A. Between successive Ds the As and Bs
alternate. Hence the pair after D is A exactly when the gap, in pairs,
is even. The ten-tick pulse gap and the other odd gap both give 1101.

The Lean proof uses the kit's Rule30AlternatingArrivals.net_of_return
and law_of_alt for this parity test. Rule30UniformEntry.uniform_entry
bounds the possible late gaps, so 1100 recurs arbitrarily late exactly
when gaps 2 or 4 occur arbitrarily late. The proof does not assert that
both possibilities are realized by single-seed evolutions. It leaves
open whether the single seed can enter alternation at all.
