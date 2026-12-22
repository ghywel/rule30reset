# A return to white that lasts forever

The sample sequence is **128 whites, 1001, then white forever**. It is the eastern half driven by 0111 from the west. Sample the first bit before each block of four updates. Bit zero is site +1. The following are two initial rows in decimal, padded on the east with white.

| Row | Occupied width | First 20 bits as an integer |
|---|---:|---:|
| 179684199508178726614185797174484110917202 | 138 | 245330 |
| 972642040210275136858283123289591812653362 | 140 | 721202 |

The useful search target is entry into permanent white after the two black readings. The earlier filter tested compatibility. A witness needs a single initial row. Once one is found, the search itself can be discarded. [verify.py](verify.py) simulates each row with the eight-entry truth table, then uses the integer update as a separate check of the prefix graph. Run `python3 -I verify.py` to reproduce [the receipt](verify.txt).

At sample 138 each row has low 27 bits 107551026. Close this prefix under four ticks with all sixteen possibilities for the four bits just beyond. There are 27 reachable states, all with first bit white. Their low 20 bits have only two values, 596274 and 694578, each with a path to 825650. From 825650 there is a path to each initial prefix. The actual orbit supplies the intervening paths. Thus membership in the strongly connected component A is proved for **every** sample. This is a finite use of the same locking mechanism as the kit’s period-four tower.

[The Lean proof](../revision/Full.lean) formalizes the second row and every finite continuation fixing its first 579 sites, since 27+4·138 suffice. It checks the paths, prefix locality and indefinite closure. [forced.py](forced.py) also checks shorter sufficient prefixes by tracking the actual known boundary. A black last known cell masks its unknown eastern neighbour on the next tick. Running `python3 -B forced.py` gives [360 and 372](forced.txt) respectively. These smaller widths are computational certificates only. No minimality is claimed.

The [five-slip](five.md) and [six-slip](lowcost.md) searches use the older external tests and additional exclusions. Their surviving schedules are only necessary possibilities. They are separate from the unconditional driven construction.
