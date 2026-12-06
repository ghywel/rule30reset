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
