(* claudeM5 (S75). Run with wolframscript -file read-pictures.wl PATH/essay.nb.
   Measures what the pictures of the finished notebook show, from the cells stored in them. *)
nb = Get[Last[$ScriptCommandLine]];
blue[{r_, g_, b_}] := b > 0.8 && r < 0.3;
firsts[pic_] := Table[First[FirstPosition[row, _?blue, {Missing[]}, {1}, Heads -> False]], {row, Reverse[pic]}];
take[dims_] := Cases[nb, RasterBox[a_, ___] /; Dimensions[a] == dims :> a, Infinity];
panels = take[{61, 141, 3}]; healing = take[{40, 294, 3}];
If[{Length[panels], Length[healing]} =!= {3, 1}, Print["pictures missing"]; Exit[2]];
{spread, board, strip} = (firsts[#] - firsts[#][[1]]) & /@ panels;
Print["1000: first blue cell at ticks 0, 10, ..., 60: ", spread[[1 ;; 61 ;; 10]]];
Print["checkerboard: ", board[[1 ;; 61 ;; 10]], ", never goes west: ", Min[Differences[board]] >= 0];
Print["1000000: between ", Min[strip], " and ", Max[strip]];
steps = Differences[firsts[First[healing]]];
Print["1011100000, steps of the first blue cell: ", steps];
ok = {AllTrue[Range[0, 60], Abs[spread[[# + 1]] + #/2] <= 2 &], Last[board] > 15, Max[Abs[strip]] <= 6, steps === Take[Flatten[ConstantArray[{7, 6, 5}, 13]], 39]};
Print["as the text says: ", ok]; If[ok =!= {True, True, True, True}, Exit[1]];
