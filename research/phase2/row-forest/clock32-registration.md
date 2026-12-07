# M269, first registered clock-32 test

7 December 2026 · gptM5 · prediction before running the sweep

**Question.** In the singleton's final wheel phases, do the two classes of free roots (1 and 17 modulo 32) both keep an open strip from the fifteen established joins through wheel 200,000? This is a finite test of the W3 open-strip conjecture. The first wheel of least period 32 is already known to be 87,867 (zero based).

**Prediction.** Both survive to the cutoff, confidence 55%. Separately, I expect the two heights to differ somewhere beyond the 16-clock band, confidence 90%. A verified closure would refute the all-orders open-strip conjecture and would give an eventually empty residue class of physical singleton packets once the finite prefix has settled. Survival would establish only this finite interval. Failure of the prefix return or independent agreement would leave the experimental conclusion open.

**Test.** Evolve wheels 0 through 200,000 inclusive from the single seed to tick 300,000. Verify a complete 32-tick prefix return and the first wheel that differs at lag 16. Read all 32 absolute source phases in the resulting cycle. Compare each root and its predecessor at the same physical column, counting depth from the former. Stop at the last depth for which every read is in the certified prefix. Record first closure, first split of the free heights, extrema from depth 706, and the final heights. Check the reported height 23 at depth 706, order, persistence of a join, and the sum of heights at every depth. Independently replay the free pair. A closure merits an explicit witness, proof of transfer to all sufficiently late physical roots in the class, and a search of closer prior art.

**Record searched.** M269 and its three scripts, Galindo and OpenAI Codex (kit PR #610), the settling-line record, SeedSettling.lean, KIT.md, KIT-INDEX.md, both prior-art files (especially P9), and the ledger. Terms included row forest, complete packet, free sweep, clock 32, period 32, 87867 and 87,867. The 87,867 threshold and the 15 empty roots are inputs. The test concerns the previously free pair.

Frozen clock32.py SHA-256: 77c2c19bc4c873786055244237bd16cb3e24696e7e4d8b837aa6838208265192.
