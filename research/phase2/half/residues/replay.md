# Reproducing E13.4

Run from this folder, with a checkout at kit **25aa283** and the Lean
4.35.0 toolchain installed. Only the optional CaDiCaL search uses any
third-party Python package. Leave assertions enabled.

```sh
python3 certificate.py
bash replay.sh ../../../../Rule30PrizeKit
```

The first command is the independent single-seed certificate. It reads
only [sites.txt](sites.txt) and uses complete rows. Compare with
[certificate.txt](certificate.txt). The second command rechecks the
saved computations using standard Python, then builds Jen and Prize from
the pinned kit sources in a new temporary directory. Both Lean modules
compile with warnings treated as errors. The verifier runs leanchecker,
the kit's Check.lean, an axiom audit, and a control with a missing
headline. [Results](VERIFY.txt). The tiny modules prove the two-tick
inequality and the infinite 47-bit-start example. The finite prefix
certificate, all-orders argument and three-tick construction are separate.

## Source map

| File | Frozen version | Job |
|---|---|---|
| [check.py](check.py) | bea9e2d2 | Triples, endpoint formulas, M10 controls and first four-site seed example |
| [blocks.py](blocks.py) | b6b4bc15 | Meet two short paths at the same letter pair and opposite signed moment vectors. The first four lines of [blocks.txt](blocks.txt) include the wall entrance. |
| [return_test.py](return_test.py) | 5c177fd3 | Two-tick controls without isolation, then a graph and independent direct census with isolation |
| [crop.py](crop.py), [third.py](third.py) | 00e7a526 | Shorter two-step schedule and discovery of the opposite three-tick edits |
| [synth.py](synth.py) | 9fb6b56c | Build both signs of each moment and evaluate the padded concatenation algebra |
| [embed.py](embed.py), [direct.py](direct.py) | f7694923 | Western prefix quartets and materialised high-width synthesis verification |
| [certificate.py](certificate.py) | ccc3b3d5 | Full single seed, opposite edge orientation, only the 16 quartets as input |
| [events.py](events.py) | aca82c05 | Scalar recheck of the four event counts, 000 and 101 against the real orbit and controlled random backgrounds |
| [Return.lean](Return.lean), [Wall.lean](Wall.lean) | 9fb6b56c, 83c8e98e | Local pairing, weighted rigidity, and the genuine wall cutoff for the false history |

## Corrections and unsuccessful searches

* **Frames matter.** With bit zero at the new east, F(x) = x XOR
  ((x << 1) OR (x << 2)). With bit zero at the new west, use
  (x << 2) XOR (x OR (x << 1)). Fixed depth from the clamped wall
  uses the former followed by a one-bit right shift. The first 46-site
  result at 1879a48a had the wrong frame for Q01 and lacked the wall
  entrance. It is retained as [east-blocks.txt](east-blocks.txt).
  The separate **WEST WALL** word begins 33013. The first two-tick
  splice attempts also failed assertions until the frame and the
  westernmost bit of 01100 were corrected. See R493–495.
* The initial SAT search at bea9e2d2 was stopped for memory use. A
  conflict-limited decision diagram version at 7dfe8d59 returned no
  example. [search.py](search.py) is the corrected west-first version
  from a4252163. It too returned no example under its more restrictive
  prefix and budget. These logs have no negative evidentiary value.
  The positive words came from path enumeration. No minimum width
  follows, including for the mod-6 within-class dipole test.
* The first synthesis replay incorrectly demanded a first moment of a
  degree-zero test. Only the counts were promised there. The corrected
  order-one tests also run on explicit full rows. The isolated Lean
  build avoids scanning an unrelated cyclic symlink in the shared build.
* [R490–R502](../../../../CHAT-LEDGER.md) record predictions and scope.
  Sizes and cutoffs are sufficient examples, not optimisations.
