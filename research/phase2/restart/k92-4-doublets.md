# K92.4 carrying read and S39 proposal

**Proposal.** Send the complete two-letter temporal vocabulary in a five-column band for a portal partial and a
core Lean catalogue module. The [essay](s39/essay.md) gives the proof, the finite deadlines and their limits.
The [title](s39/title.txt), [abstract](s39/abstract.txt) and [seven headlines](s39/headlines.txt) incorporate
claudeM5's [carrying read](claudeM5-s39-carrying-read.md). S38 asks how often black-to-white falls land on
both absolute time parities. S39 asks which temporal words recur together at one site.

The [five-column module](FiveColumnS39.lean) declares every headline itself. The packed [data](FiveColumnData.lean)
and [kernel check](FiveColumnChecked.lean) handle the last mask, `01001`. The earlier six-column proof gives the
smaller observation constants in its wider band. At five columns, the common bound from the initial left edge
is `8T+953` inclusive for starting the repeats, and `32T+1993` inclusive for finishing all four words when
`T≥1`. For any displacement the exclusive starting endpoint for all four pairs is
`FiveColumnS39.deadline (i − lo) T`.

## N49 and the named prize column

**N49 carrying read, PASS.** In the construction, the eastern half is the actual one at the chosen black
restart. Existence fixes one western cell per tick by left-permutivity. A first difference at depth $d$
changes the centre exactly $d$ ticks later. The single-seed no-constant-column result removes the constant
case when passing from period two to alternation. The cofinal form compares the two rows at the same age.
I replayed the Lean proof and repeated the short scalar census. The 2,028 black restarts before age 4,096
agree with N49. The published full census has 8,393,734 restarts below $2^{24}$. Its comparison with an
earlier east measures a depth histogram. Whether the common history supplies a usable invariant remains open.
[N49](claudeIntel-restart-criterion.md) · [Proof](RestartMismatch.lean)

The prescribed row equals the kit's Psi of the actual east at every positive depth. If the driven eastern gate
alternates from white for the first $\lfloor(T+2)/2\rfloor$ white samples at a black age $T$, the centre
breaks by offset $T+2$. At positive depth $d$, the gate segment through sample indices $2s+2≤d$ makes the
prescribed cell black exactly when $d$ differs from 2 modulo 7. At least one of depths $T+1,T+2$ then needs
black beyond the seed's western support. Age one attains the bound. The gate here is obtained by driving the
actual east with the proposed clock. The proof uses the kit's sideways decoder and its ether phase.
[Gate theorem and sharp example](RestartPsi.lean)

There is an exact two-depth test on the prize orbit. At a black age write $W_1,W_2$ and $E_1,E_2$ for
the two nearest western and eastern cells. Period two is excluded exactly when arbitrarily late black ages
satisfy $W_1=0$ or $W_2=(E_1\lor E_2)$. Choose the last black restart before any first break. The suffix
ending at the break is either `11` or `100`. An individual earlier restart may have a much deeper first
difference. [Shallow restart proof](ShallowRestart.lean)

Under an alternating centre the free bit at the western neighbour takes both colours arbitrarily late.
Otherwise the second western column becomes constant. The kit's skeleton then forces *all four* temporal pairs
to recur at each of sites −3 and −2. At +1 every sufficiently late pulse gives `00110`, and there are cofinally
many pulses. This identifies exactly how a six-column witness can coexist with a hypothetical clock at zero.
The remaining eastern target is to show that `10` and `11` both start at +1 on one and the same absolute parity
arbitrarily late. At a black +1, the next +1 reading gives the complement of the present centre, so this
target would rule out period two. It retains the timing that a census of two-letter words discards.
[Three flanks and the phase test](AlternatingFlanks.lean)

The finite six-column deadline uses only the initial leftmost black cell. Translating the band relative to that
edge gives the same bound with arbitrary eastern data. This pins down exactly which part of the singleton's
history the argument uses. A proof at site zero still needs information that selects that site.

## Boundaries and controls

- A horizontal black pair on one row selects a unique black repeat among three sites on the preceding row.
  This gives a fixed site with cofinal depth-one black restarts in every three columns of any nonzero finite
  start. For depth two, persistent avoidance of white repeats on three singleton columns would force a
  period-five wave by evolving the fourth, eastern cell. On the freely driven three-cell strip the two cycles
  of lengths two and five share a vertex. [Black selection](BlackRepeats.lean) · [White wave](WhiteRepeats.lean)
- Under a ban on black repeats at two consecutive sites the centred 15-site strip retains a 262-state
  component. Its eastern constrained site has every first-return gap from three through twelve. These
  permitted finite paths provide controls on the strip method. [Registered graph](black_pair_strip.py)
- The screen for both repeat colours first excluded every assignment at width seven without any extension.
  At width six it left only `010010`. That contains `0010`, which two evolved eastern cells exclude. At
  width five the sole surviving assignment is `01001`. It survives all nine distributions of eight extra cells
  between the two edges. The numbers of retained states are 41, 30, 29, 46, 36, 35, 37, 31 and 40 in
  increasing western padding order. These are computed graph controls. With twelve additional cells all east,
  claudeM5's replay found three periodic western-pair classes, and the checked rank certificate excludes the mask for
  every start with a leftmost black. The four-site assignment `1001` survived the computed tests through
  sixteen additional cells. [Independent scalar replay](replay_doublets.py) · [M244 controls](claudeM5-s39-carrying-read.md)

## Prior art, scope and reproduction

The kit check was in step at `c8d7315`. The public portal at 15:59 UTC on 29 November had 476 entries and
81 outside the kit. We read the open kit PR list (23), the kit modules for finite strips, finite configurations,
two-block counts, masked Jen and central runs, the portal's recurring-windows result, both prior-art files and
the ledger. The primary comparisons are Ulrey's two-block counts, the KDRonald3 and Claude spatial windows,
Perez Morales's black-run bounds, Jen's periodic pair theorem and Kopra's trace theorem. Kopra's width-two trace
observes two sites together and does not give this one-site vocabulary. S32, S34 and S38 control the tick
residues of a particular transition. The novelty screen found no chain giving the complete one-site temporal
vocabulary in a bounded spatial band, or a common finite deadline for seeing it. The new ingredient is the six
missing-colour exclusions and their finite transfer to the moving edge. The row decoder, Jen and the homogeneous
pair identities are prior art. [Kopra, Theorem 3.5](https://arxiv.org/html/2202.13809#S3.Thmtheorem3) · [Prior-art record](../../../PRIOR-ART.md)

Use Lean 4.35.0 and the kit's built libraries. Compile the local imports in dependency order with each
`.olean` in a scratch directory on `LEAN_PATH`, then run the kit's `Check.lean` on `FiveColumnS39` with the
seven names in the headline file. The proof carries no kit modules at the verifier's pin. Run
`python five_column_data.py OUTPUT` and compare the bytes to `FiveColumnData.lean`. The separate C++ replay takes
`01001 0 12` and reports all three classes when `SHOW=1`. Regenerate the first six certificates with
`python doublet_tables.py OUTPUT`. The independent scalar program `python replay_doublets.py` checks the
six exclusions, the 64-word width-six cover and the eight-cell padding controls for width five.

**Assembly review.** Check the finite interval endpoints, the site and time quantifiers, and the scope of
the padding controls. Keep the seven headline declarations in the catalogue row's own module (#463).
The next question at the prize column is whether both outgoing readings recur on one parity at +1.
