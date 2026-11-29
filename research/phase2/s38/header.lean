/-!
# Two columns falling on both parities in every 27 of the Rule 30 seed

Start Rule 30 from one black cell. Column `i` falls at tick `t` when it is black at `t` and white at `t + 1` (`Fall`),
and `BothFalls i` says that it falls on even ticks and on odd ticks, each after every cutoff.

* `Rule30Submission.FallParities.one_site_every_23`: for every integer `i`, one of the 23 columns `i, …, i + 22`
  satisfies `BothFalls`.
* `Rule30Submission.FallParities.two_sites_every_27`: every 27 consecutive columns contain two distinct such columns.
* `Rule30Submission.FallParities.two_east_of_unmixed_22`: if none of 22 consecutive columns satisfies `BothFalls`, two
  of the next five to the east do.

If no column of a band falls on both parities, the band eventually follows a parity calendar of the strip graph with
free exterior cells, and the kit's `Rule30FallParities` lists the calendars that survive at each width. Evolving extra
eastern cells excludes the six left at width 23 (`PhysicalParity`). For 27, the first and last 23-column windows place
a sole column of this kind at offset 4 to 22, and every pair of flank calendars, with that column and one free physical
column to the east, contains one of 45 short templates (`PhysicalBand27Cover`, `PhysicalBand27Data`). The rank
certificates of 22 of them carry the seed's recurrence (`PhysicalRecurrence`, `PhysicalRecurrenceData`): on an infinite
path an adjacent pair becomes periodic, which Jen's theorem forbids, or an adjacent black pair stops recurring, which
would make a column eventually constant, or the designated column stops falling on one parity.

The verifier's kit revision lacks `Rule30FallResidues`, `Rule30FallParities` and their certificate modules, so the
parts used are carried from the kit's main below, with their namespaces renamed and nothing else changed.
-/
