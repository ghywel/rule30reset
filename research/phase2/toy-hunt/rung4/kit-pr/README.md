# Kit form of portal entry R30-20261206-71f4c7

The kit pull request carries the entry's sixteen research modules as thirteen kit files, at kit `46066f9`.

- **Six of packet a's seven kit files** are carried unchanged from the earlier kit form: `../packet-b/kit-map.json`
  and `../packet-b/kit-src/DrivenWindow.lean`, which merges the white-phase theorem into `Rule30DrivenWindow`.
- **The other seven,** including a new `Rule30HybridNinety`. `python3 kit_form.py KIT_ROOT` writes them from
  `../packet-b/src` with the edits in `kit-map.json`. Each edit asserts how many times it applies.
- **The hybrid row.** `kit-src/HybridNinety.lean` merges `HybridCentre`, `HybridObservers` and `HybridCylinders`.
  The cylinder constructions go in as the section `Cylinders`.
- **Text.** `kit_rows.md` holds the three catalogue rows, and `pr-body.md` the PR text.
- **Receipts** are in `kit/`:
  - the stock partial checks of the three rows with their headlines;
  - the patch.

| Research module | Kit module |
|---|---|
| `Carpet` | `Rule30Certificates.DrivenCarpet` |
| `DrivenWest` | `Rule30Certificates.DrivenWest` |
| `DrivenFront` | `Rule30Certificates.DrivenFront` |
| `WindowMargin`, `WhitePhase` | `Rule30DrivenWindow` |
| `WestControl` | `Rule30Certificates.DrivenWestControl` |
| `HybridEast` | `Rule30Certificates.HybridEast` |
| `WindowLog` | `Rule30Certificates.DrivenWallRate` |
| `WireLog` | `Rule30Certificates.DrivenWireRate` |
| `LeftmostWindow` | `Rule30DrivenLogWindow` |
| `TailNinety` | `Rule30Certificates.HybridTail` |
| `TailControl` | `Rule30Certificates.HybridTailControl` |
| `DenseControl` | `Rule30Certificates.HybridDenseControl` |
| `HybridCentre`, `HybridObservers`, `HybridCylinders` | `Rule30HybridNinety` |
