(* Reconstruct the two exact strip heights around the clock change. The first line
should reach zero at 62,579. A simultaneous zero would contradict the height sum. *)
width = 90000; mask = 2^width-1;
next[x_] := BitAnd[BitXor[4 x, BitOr[2 x, x]], mask];
epoch = 128000;
row = Nest[next, 1, epoch];
phases = NestList[next, row, 31];
If[next[Last[phases]] != row, Exit[1]];
waits = ConstantArray[0, 4];
sources = {0, 1, 16, 17};
points = Reap[Do[
  old = waits;
  Do[
    w = depth + old[[i]];
    If[w >= width, Exit[2]];
    t = Mod[sources[[i]] + old[[i]], 32];
    waits[[i]] += 1 - BitGet[phases[[1+t]], w],
    {i, 4}];
  If[depth+1 >= 61850,
    Sow[{depth+1, 1 + waits[[2]] - old[[1]], 1 + waits[[4]] - old[[3]]}]],
  {depth, 0, 62749}]][[2,1]];
If[SelectFirst[points, #[[2]]==0 &][[1]] != 62579, Exit[3]];
colors = {RGBColor[.61,.20,.09], RGBColor[.09,.37,.55]};
graph = ListLinePlot[{points[[All,{1,2}]], points[[All,{1,3}]]},
  PlotStyle -> (Directive[#,AbsoluteThickness[1.8]] & /@ colors),
  Frame -> True, Axes -> False, FrameStyle -> GrayLevel[.25],
  FrameLabel -> {"Columns crossed by the later sweep", "Strip height (ticks)"},
  Background -> White, BaseStyle -> {FontColor -> Black, FontFamily -> "Helvetica", FontSize -> 15},
  PlotRange -> {{61850,62750},{-2,59}}, PlotRangePadding -> None,
  PlotLegends -> Placed[LineLegend[colors, {"Root 1 mod 32","Root 17 mod 32"}, LabelStyle -> {Black, FontFamily -> "Helvetica"}], Above],
  GridLines -> {{61955,62579},{0,16,32,48}},
  GridLinesStyle -> Directive[GrayLevel[.78], Dashed], ImageSize -> 740,
  FrameTicks -> {{{0, 8, 16, 24, 32, 40, 48, 56}, None},
    {{{61955, "61,955"},{62200,"62,200"},{62400,"62,400"},{62579,"62,579"},{62750,"62,750"}},None}}];
Export[FileNameJoin[{DirectoryName[$InputFileName], "clock32-strip.png"}],Rasterize[graph, "Image", Background -> White, ImageResolution -> 140]];
