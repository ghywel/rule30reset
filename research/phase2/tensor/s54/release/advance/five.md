## Changes of type at five slips

The same exhaustive argument applies at cost five when exactly one endpoint is white. After the 2,600-row budget, the white-to-phase-zero records with slips (0, 3, 16, 18, 34) and (0, 3, 34, 44, 46) can be eliminated by a further check. Testing these full records of 263 and 275 samples with budget 8,000 empties a layer. The remaining possibilities are

| Phase before | Phase after | Slip offsets from the first slip |
|---|---|---|
| 6 | White | 0, 10, 12, 22, 25 |
| White | 0 | 0, 3, 6, 16, 18 |
| White | 3 | 0, 3, 13, 15, 25 |
| White | 16 | 0, 2, 12, 15, 18 |
| White | 16 | 0, 2, 12, 15, 46 |

In particular every change to white at cost five is immediate. Starting with the first changed output the samples are white throughout the rest of the bracket. A change from white at cost five starts the new motif immediately, with at most one missing black sample at offset 18 from that first changed output. In that case the missing sample becomes black one period later.

Run `python3 -I lowcost.py path/to/schedule.cpp five`, then `python3 -I phase0.py path/to/schedule.cpp`. As for the nonwhite transitions, the listed cases are necessary forms. No assertion of attainability is made.
