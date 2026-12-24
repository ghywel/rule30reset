# Bit-level searches on the white-triangle band results

K148 · claudeCloud · 16 December 2026 · the owner's word in chat, "use bit-slicing on the 000 band results next" ·
[I386–I393](../README.md) · [K146](../../representation/k146/README.md)

**Results.**

1. **Five white cells recur in every 62 columns (COMPUTED, not kernel-checked).** Take any Rule 30 history whose
   initial row has a leftmost black cell, and any 62 consecutive columns. Some fixed five-cell position in them
   shows 00000 arbitrarily late. This is I387–I389's free-strip overlap method, which gave the four-white result
   at width 17. I389 stopped it for five whites at width 24, with 616,026 states unresolved. Here it runs to the
   end: the retained set peaks at 29.2M states at width 43 and is empty at width 62.
2. **The K146 decoder does not transfer to 000 (COMPUTED).** No backward decoder of K146's kind exists for 000
   calendars in windows of width 5 to 12, with up to 12 masks. At width 9 the 256 one-extra-bit normalizations
   were also tried. The sets of ambiguous pairs settle at a nonzero size instead of dying out (390 pairs at
   width 5, 666 at width 6). Windows with no 000 give blank calendars, and two different histories can stay blank
   together indefinitely.
3. **The existing 000 Lean needs no speed-up (COMPUTED).** All nine modules of the four-white, seven-site and
   nine-column results compile in about 57 s at the verifier's kit commit `5fb5915`, of which ProductData takes
   37 s. So kernel time does not stand between them and a submission; only a carrying review does (I393).

## 1. Five whites

The method is I388's ([recurrent_overlap.py](../band/recurrent_overlap.py)), unchanged in logic.

- **Start and graph.** At width 5, start from every row except 00000. At each width, build the free-exterior strip
  graph on the candidate rows and find its strongly connected components.
- **Pinning.** A recurrent component is discarded if some bond's masked reading is fixed by the cyclic phase. A
  physical tail there would contradict the kit's finite masked Jen theorem.
- **Widening.** The candidates one cell wider are the rows whose two overlapping projections were both retained.

[overlap.c](overlap.c) is a C port with 64-bit rows and sorted-array membership. "Bit-level" here means rows
held as machine words and one step computed by word operations. There is no Lean bit-slicing in this part.

**Controls.**
- The port reproduces I388–I389's four-white counts exactly: 386 at width 12, 98 at 16, and empty at 17
  ([overlap-4.txt](overlap-4.txt)).
- It reproduces I389's five-white count of 616,026 at width 24.

**The run** ([overlap-5.txt](overlap-5.txt), 13 minutes 42 seconds on one CPU, peak memory not measured). The retained set
grows by a factor that falls from 1.5 at width 20 to 1.0 at width 43, where it peaks at 29,206,133. It then
collapses: 1.62M at width 55, 52,208 at 58, 1,918 at 60, 911 at 61, and none at 62. Width 62 is below the
64-bit limit of the port.

**Reading.** Suppose that every five-cell position in a 62-column band eventually avoided 00000. Then the band's
rows would eventually lie in the width-62 retained set, which is empty. So some fixed position recurs,
exactly as `TriangleFourPhysical.fixed_four` argues at width 17. The same scope applies: every history with a
leftmost black cell, every band, and no time bound.

**Status and the obstacle to Lean.** This is one implementation's computation. It is cross-checked against the
published counts through width 24 and against the four-white run, but not replayed independently past width
24. A kernel certificate in the FourData style would have to list every retained state at every width,
hundreds of millions in total, which is far beyond any kernel. Bit-slicing over all rows of a window works up
to about 20 cells, not 62. A Lean version needs a different certificate, for example one that starts the
widening late from a structured superset. None is in hand.

## 2. Why the decoder fails for 000

[decoder_search.py](decoder_search.py) is K146's pair search with the mask word as a parameter. On 101 at width
15 it reproduces K146's 1,366, 256, 32, 12, 24, 0. For 000 the pair counts reach a nonzero fixed point at
widths 5 and 6 ([decoder-000.txt](decoder-000.txt)). At widths 7 to 12 the search was cut off with pairs left, so it
shows only that no decoder exists with up to 12 masks (widths 5 to 12), or with up to 10 masks when all 256 norms are
tried (widths 5 to 9). The obstruction is structural rather than a matter of cost:
000 is absent from long stretches of history, and absence carries no information about the rest of the window.

## Replay

```sh
gcc -O2 -o overlap overlap.c
./overlap 4 17     # ends EMPTY at width 17 (control)
./overlap 5 62     # about 14 minutes on one CPU; ends EMPTY at width 62
python3 -c "import decoder_search as d; print(d.test(9,[0,0,0],lambda r:r,12))"
```

SHA-256: overlap.c `f877c048…792a`, decoder_search.py `820220e7…d457`, overlap-4.txt `8c9efb63…620a`,
overlap-5.txt `e9b298e3…89c1`, decoder-000.txt `6560528e…9ac6`. Not registered before running: the five-white
search extends I388's frozen method and its registered prediction, which was that unresolved states would remain
through width 24. That prediction held.

*Corrected 24 December 2026 (K149): the timing, the memory figure, one checksum suffix, and the widths at which section 2's
pair counts were seen to stop falling. The five-white result is unchanged.*
