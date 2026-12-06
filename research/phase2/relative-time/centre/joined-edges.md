# Joined westward news edges

## Registration

Compare all 7,875 unordered pairs of extra black cells with offsets in
{3,…,128}. Each edge is the westernmost difference from the same
unperturbed singleton when just one cell is added. A pair first joins when
the edge positions coincide and first splits on a later tick when they
differ. An event counts only strictly before either flip is heard at the
centre, through the inclusive observation limit 1,024. Count once per pair
the first join, subsequent split, and subsequent rejoin. Report endpoint
co-location separately, including pairs that first coincide at hearing.
The denominator for the splitting fraction is pairs with a pre-hearing
join. Early joins have more follow-up than late joins.

Before running, I predict at least one split and at least one rejoin
(confidence 0.95 and 0.85 respectively). I expect fewer than 90% of the
joined pairs to split before their cutoff (0.65). If all joins persist,
this range supports coalescing paths. A split gives a finite counterexample
to that interpretation. All split transitions must follow a black cell
immediately west of the common edge on the previous baseline row: a white
parent sends both edges one site west. Check all first-hearing times against
K127's separate C program.

Record searched with `python tools/find_known.py "joined edges" "shared
doors" "separate again" "first hearing"`. K127 lists 236 first-hearing
ticks for 4,094 perturbations and explicitly leaves separation unmeasured.

## Results

All 126 centres heard the extra cell before tick 1,024. Their first-hearing
times exactly matched the independently written K127 C program. Of 7,875
pairs, 1,787 joined before first hearing, **1,588 of those split (88.86%)**,
and 1,177 of the split pairs later rejoined. All three registered predictions
held. Of 4,157 split transitions, all 4,157 followed a black parent.

There were 540 pairs sharing their first-hearing tick. They were already
together at site +1 one tick earlier. Conversely, if one edge is about to
reach the centre and the other shares its site at that tick, both are at +1
with the same white parent and both are heard next. Thus endpoint co-location
and a pre-hearing join count different events.

The simplest witness adds a cell at +3 or +4 in separate histories. Both
edges occupy site +2 at tick 2. At tick 4 they occupy +1 and +2, then both
occupy +1 at tick 5. The +3 perturbation is heard at tick 7. A separate
hand-sized replay with sets of black sites reproduced these coordinates.
A common edge can hide a difference farther east. In a binary row, two
perturbations first differing from the baseline at the same site agree
with each other through that site. Their eastern differences survive and
can separate the edges again.

[Exact counts and witness](joined-edges-results.json) · [Frozen program](gptIntel_joined_edges.py)
