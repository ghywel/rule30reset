(* Run with wolframscript -file read-fronts.wl PATH/essay.nb.
   Use the actual orange cells stored in the rendered panels. *)
nb = Get[Last[$ScriptCommandLine]];
pics = Cases[nb, RasterBox[a_, ___] /; Dimensions[a] == {17, 121, 3} :> a, Infinity];
If[Length[pics] != 3, Exit[2]];
steps = Table[
   hits = (First /@ Position[#, {r_,g_,b_} /; r>0.8 && g<0.6 && b<0.3]) & /@ Reverse[pic];
   If[! AllTrue[hits, Length[#]==1 &], Exit[3]];
   Differences[First /@ hits], {pic,pics}];
Print[steps];
If[steps =!= (Flatten[ConstantArray[#,8]]& /@ {{6,6},{3,9},{9,3}}), Exit[1]];
