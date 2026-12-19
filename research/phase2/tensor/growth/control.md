# Control for the moving-edge argument

This infinite pair of words is **not** asserted to arise from Rule 30 with finite support.
It tests how far one can push a proof using only a moving-edge deadline, a vocabulary cap
and separation of *observed* histories. The test does not address omissions required to
be sound on all full Rule 30 histories.

Let C be white on even dates and black on odd dates. Let W = 1 on odd dates, as forced
by the next C. Write the even-date subsequence W(2r) as follows. For large successive
integers j, use a block of repeated copies of

    11 00 [payload for j] 00 f 00

where f is 0 except in the last copy in each block, in which it is 1. Encode each of
the h binary digits of j, most significant first, as that digit followed by h zeros.
Thus the word length is L_j = h(h+1)+9, the only marker 11 is at the start, and the
word between any two consecutive markers determines both j and f. Write e_j for the
white index of the 1-flag in block j, and t_j=2e_j for its date. Choose the number
of repetitions to make e_j = 2^j + j² + O(L_j). This is possible successively since
e_j−e_{j−1} is an arbitrary positive multiple of L_j. Finitely many initial dates
can be disregarded.

* **Separation.** At any late white index, the last two completed markers in the
  strict past determine a whole copy with its flag, hence the identity of the next
  copy (increment j if the flag is set) and the current position. If the position is
  just after that copy, in the next incomplete marker, this too is predictable.
  A lookback of 10 L_j dates suffices. Predict the current bit by setting its flag
  to zero if needed. This fails precisely on the switches t_j. There assign memory
  M(t_j) = t_j−t_{j−1}+10 L_j, enough to include the entire flagged copy j−1 and
  its following marker. That flagged copy occurs once, so the current past of
  length M(t_j) occurs at no other date. Give all other white dates M(t)=10 L_j
  and black dates zero. If two late dates have equal past W and C for at least
  their two memory requirements and common present C, their current W agrees.
  Consequently a constant label satisfies the observed-history separation property.
* **Deadline.** For late starts a<b with equal C phase, a long enough agreement must
  end before b ticks have elapsed. Let j label the block at the first white date
  at or after b. Examine the first two *whole* markers starting in the later
  window. They occur in O(L_j) ticks. If they enclose a flagged copy, equality
  across the windows is impossible by uniqueness. If they enclose the first copy
  of block j+1, equality is again impossible since no earlier copy of j+1 exists.
  Otherwise they identify an unflagged copy j and the same aligned offset in both
  windows. The later window's switch f=1 at t_j then falls on an earlier
  unflagged copy. The first disagreement offset is bounded above by
  max(O(L_j),t_j−b). The deficit below b tends to infinity because
  2t_{j−1}−t_j grows as 2j² and L_j=O(log²j).
* **Vocabulary.** For length n on the white subsequence, if the starting h is
  less than √n, there are at most 2^√n choices of j. The offset within the copy
  and truncated distance to the next 1-flag each have O(n) possibilities. Together
  they determine the factor. With h at least √n, markers are at least n apart
  and payload ones at least √n apart, with at most two boundary words, so there
  are O(√n) ones. This gives a total upper bound 2^O(√n log n), also valid after
  restoring black dates. In particular the abstract temporal entropy is zero.
* **Mass.** For any fixed c>0, the positive excess E(t)=(M(t)−c log₂(t+1))₊ is
  eventually concentrated at switches. There are log₂ X+O(1) of these before X.
  Their excess through the j-th switch sums to t_j + O(j²+j log² j) by telescoping.
  Therefore the lower and upper limits of X⁻¹∑_{t<X} E(t) are exactly 1/2 and 1.

The construction leaves genuine Rule 30 constraints available, in particular that an
omitted reading must be determined against *all* compatible launches, even ones absent
from the observed word.
