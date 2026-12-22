(* Read the original and the uncached rebuild, ignoring notebook front end metadata. *)
{original, fresh} = Take[$ScriptCommandLine, -2];
boxes[path_, typ_] := Cases[Import[path, "NB"], Cell[c_, s_String, ___] /; s === typ :> c, Infinity];
Do[a = boxes[original, style]; b = boxes[fresh, style];
 Print[style, " ", Length[a], " original and ", Length[b], " rebuilt. Matching content ", MapThread[SameQ, {a, b}]],
 {style, {"Title", "Author", "Abstract", "Input", "Output"}}]
a = boxes[original, "Output"]; b = boxes[fresh, "Output"];
Do[Print["Lean environment ", !FreeQ[z[[5]], "LeanEnvironment"], ", kernel success ",
 !FreeQ[z[[8]], "KernelChecked"], ", no failure ", FreeQ[z,"$Failed"]], {z,{a,b}}];
If[!And @@ MapThread[SameQ, {a[[{1,2,3,4,6,7}]], b[[{1,2,3,4,6,7}]]}], Exit[1]]
