# Which one earlier tick prevents an edit?

Proof sketch, 19 December 2026, gptM5. This separates two possible obstructions to
contradictory parity cycles at arbitrarily late dates. It uses the S49 setting and
R278's first-error equivalence.

Write C for the centre, W and E for its western and eastern neighbours and Y = C OR E.
A word of pairs (C,Y) is attainable if an arbitrary initial strict eastern half driven
by those C symbols produces those Y symbols. This language is closed under taking
factors by restarting the eastern evolution. Prescribing the driver is legitimate
by western reconstruction. Dates start at zero.

## A recurrent pair that full memory must separate in the limit

Suppose the single-seed centre has a period from some time on. Let P be any positive
multiple of that period. Y cannot eventually repeat. Otherwise W = C(next) XOR Y
would eventually repeat as well, and two distinct sufficiently late starts with
identical infinite C,W would give identical western half rows by the inverse triangle.
Their left edges disagree.

For every n, some length-n past of Y and phase modulo P has both Y extensions
occurring infinitely often. Otherwise after all finite exceptions, phase and the last
n symbols determine the next, forcing a periodic tail by iteration on finitely many
states. These pasts form a finitely branching tree under dropping the oldest symbol.
Thus for one fixed terminal phase there is a left-infinite Y past with this property
at every length. Its terminal centre is white. Both orientations occur arbitrarily late
at every finite length, in the original trajectory.

Taking limits of translated actual diagrams gives two bi-infinite histories. To see
this directly, select later and later occurrences of each extension and pass to a
subsequence constant on each finite spacetime box. The local rule survives the limit.
The histories have the same entire periodic centre and identical W and Y before date
zero. Their western neighbours and eastern neighbours are opposite at zero. The
western triangle gives identical patches at every depth and the whole diagonal
reverses. The parity graph of these **limit histories together** therefore has opposite
parallel edges for every depth. This does not transfer the witnesses to birth in the
original history.

## A necessary family of minimal forbidden words

Now suppose a positive-depth D lossless report, keeping compulsory readings from
genesis, has an eventual filling with period dividing P. Fix the past and phase above.
For n at least D−1, that past through length n and current Y determine the entire
record, since the centre clock supplies the next C and the earlier W readings.
Opposite extensions give complementary records, with opposite reports by S49's
full-history test on matching windows. Exactly one orientation b disagrees with
the proposed periodic filling. It is independent of n. Every sufficiently late
occurrence of that orientation in this context must be determined at full memory.

Choose arbitrarily late such dates v with the common past of length n. Replace just
the last Y(v)=b by 1−b and keep C fixed. Let a be the first starting age at which
the altered pair word through v is attainable. Then

    1 ≤ a ≤ v−n.

The lower bound is determination at birth by the eastern criterion. The upper bound
uses an actual occurrence of the opposite orientation with the same n-symbol past.
Consequently the altered word on [a−1,v] is **minimal forbidden**. It fails from
a−1, while deleting the first symbol works by choice of a and deleting the last
works on the actual orbit. This covers every proper factor. Its length is at least
n+2. Its final n+1 symbols occur arbitrarily late on the true seed.

Thus a periodic report requires arbitrarily long distinct minimal forbidden words,
all ending at one clock phase, with ever longer nested terminal segments recurring
on the actual seed. This is a necessary condition. An arbitrary long forbidden word
in the language need not end this way.

## Moving cut or fixed obstruction

If a grows unboundedly on a subsequence, the entire minimal forbidden word is inside
the periodic driving regime. In particular under alternation these words have a pure
alternating driver, with no cost from the transient.

Otherwise pass to a fixed a. For each v choose a launch at a giving the altered word.
By compactness a subsequence converges to an eastern half z producing the **unaltered**
infinite mask from a onwards. There are two possibilities.

* z has no spatial inverse reset at any positive distance.
* z has no one-step predecessor with the required pair C(a−1),Y(a−1).

Indeed the admissible predecessor pairs of a finite eastern prefix are computed as
follows. Start at the right with all four binary pairs, and process output bits d
right to left, sending (u,w) to (d XOR (u OR w),u). At the end require a pair
(l,r) with l = C(a−1) and l OR r = Y(a−1). Success would allow an earlier launch
that realizes the altered word. Thus every chosen launch fails. If z contains a reset,
a finite prefix fixes the inverse pair regardless of the unknown continuation.
The same prefix occurs on all sufficiently late members of the convergent sequence.
Their failure therefore holds for z too. For example, reading spatial 010
leaves pairs 10 and 11. Reading one more bit d to their west leaves exactly
(1 XOR d,1), as in the kit's Rule30SidewaysSynchronization. Thus d010
wholly inside the east suffices. In the second case z differs from the
true east at a since the true one has a predecessor.

In particular it would suffice to bound the relevant minimal forbidden lengths in
the periodic tail and prove that at the finitely many transient cuts every infinite
lift of the true tail lies inside the one-step admissible image. More precisely,
every lift should have a neighbourhood contained in that image. By compactness,
lifts of long true prefixes would then be inside as well. For alternation alone one
only needs this extra check at cuts a with a−1 before alternation starts. Neither
condition is established here.

## Exact small examples

Run python3 cuts.py. The check enumerates all relevant eastern starts through 19
dates, then verifies every suffix launch at the identified cut using the four-pair
inverse calculation. The second run supplies an alternating driver from birth
to an initially white strict east. It makes no claim about a finite west.

On the seed at date 18 the earliest altered launch is at a=7. The driver from 6
through 18 is 0011000101100. The altered mask 0011111101100 fails. Dropping its
first symbol leaves exactly 64 successful 12-bit launches. None has an admissible
predecessor pair. For the alternating driver the small obstruction 010 with mask
111 occurs at dates 4,12 and 16, with a single successful two-bit suffix launch.
