/-!
# Falling parities at named sites west of a period-two Rule 30 centre

A column of Rule 30 from a single black cell *falls* at tick `t` when it is black at `t` and white at `t + 1`
(`Fall`). `Cofinal i r` says that column `i` falls at ticks of parity `r` after every cutoff, and `Mixed i` that it
does so at both parities. Depth `d` is the column `-d`; the prize centre is column 0.

Suppose the centre column eventually has period two (`center (t + 2) = center t` from some tick on).

* `Rule30Submission.WesternPeriodTwo.forced_western_calendar`: there is a parity `a` such that the centre and each of
  its first eight western sites fall arbitrarily late on parity `a`, and from some tick on on no other parity, except
  depth two, where both hold with the other parity.
* `Rule30Submission.WesternPeriodTwo.no_period_two_of_calendar`: so two of these nine sites that fall arbitrarily late
  on parities outside that pattern exclude period two. One mixed site among them is the case of a single site.
* `Rule30Submission.WesternPeriodTwo.western_localization_of_period_two`: farther west, either depth 17 is mixed or
  every depth from 9 through 16 is. `no_period_two_of_western_omissions` is the resulting test at two named sites.

The kit's period-two skeleton (`Rule30PeriodTwo`) normalizes the tail to a black-first clock and shows that the readings
`s` of column `-1` on white-centre ticks never hold two consecutive whites. `cell_left` then reconstructs every western
column from `s` (`reconstruct`). Five symbols of `s` decide the falling phases at depths 1 to 8 (`no_western_fall`). For
the far sites, a fall omitted at depth `d` and one at depth 17 leave a graph of ten-symbol words; 32 kernel-checked
rank certificates (`checkGolden`) show that every infinite path makes `s` eventually periodic. Then column `-1` and the
centre are both eventually periodic, which Jen's theorem forbids.

The kit's revision at the verifier lacks three kit modules the proof uses. They are carried in
`Rule30Submission.KitFallResidues` (`Rule30Certificates.FallResidueStrip` whole, and the definitions `Fall` and
`Cofinal` of `Rule30FallResidues`) and `Rule30Submission.FallParities` (`Rule30Certificates.FallParityLag` whole,
from the kit pull request of the entry R30-20261128-8c0abe).
-/
