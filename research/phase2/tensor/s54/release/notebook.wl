(* Compare the actual cell contents, ignoring transient front-end cell IDs. *)
{original, fresh} = Take[$ScriptCommandLine, -2];
check[x_, msg_] := If[TrueQ[x], Print[msg], Print["Failed ", msg]; Exit[1]]
cells[file_] := Cases[Import[file, "NB"], Cell[c_, s_String, ___] :> {s,c}, Infinity];
a = cells[original]; b = cells[fresh];
check[Length[a] > 0 && a[[All, 1]] === b[[All, 1]], "Same structure for " <> ToString[Length[a]] <> " cells."];
check[DeleteCases[a, {"Output", _}] === DeleteCases[b, {"Output", _}], "All non-output cells match."];
outputs[cs_] := Cases[cs, {"Output", c_} :> c];
u = outputs[a]; v = outputs[b];
check[Length[u] == 7 && Count[a, {"Input", _}] == 7, "Seven inputs and seven outputs."];
static = {1,2,3,5,6};
check[u[[static]] === v[[static]], "All exhibits, directory check, theorem types and axioms match."];
norm[s_] := StringReplace[s, RegularExpression["LeanLinkTmp[0-9]+x[0-9]+"] -> "TemporaryModule"];
terms[expr_] := Sort[Cases[expr, Wolfram`LeanLink`LeanTerm[as_Association] :> {norm[as["Name"]],as["Kind"]}, Infinity]];
ta = terms[u[[4]]]; tb = terms[v[[4]]];
check[Length[ta] > 0 && ta === tb, "Same " <> ToString[Length[ta]] <> " Lean names and kinds after sorting and normalizing the temporary module."];
kernel[expr_] := Cases[expr, Success["KernelChecked", as_Association] :>
  {as["Declarations"], norm[as["Module"]], as["MessageTemplate"], as["MessageParameters"] /. s_String :> norm[s]}, Infinity];
check[kernel[u[[7]]] === kernel[v[[7]]] && MatchQ[kernel[u[[7]]], {{602, "TemporaryModule", _String, {602, "TemporaryModule"}}}],
      "Matching successful kernel checks of 602 declarations after normalizing the temporary module."];
