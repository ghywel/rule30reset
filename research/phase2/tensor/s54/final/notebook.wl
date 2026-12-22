(* Compare the actual cell contents, ignoring transient front-end cell IDs. *)
{original, fresh} = Take[$ScriptCommandLine, -2];
check[x_, msg_] := If[TrueQ[x], Print[msg], Print["Failed ", msg]; Exit[1]]
cells[file_] := Cases[Import[file, "NB"], Cell[c_, s_String, ___] :> {s,c}, Infinity];
a = cells[original]; b = cells[fresh];
check[Length[a] > 0 && a[[All, 1]] === b[[All, 1]], "Same structure for " <> ToString[Length[a]] <> " cells."];
old = " has the same trap.";
fixed = " shares the 26 prefixes in Condrey\[CloseCurlyQuote]s set and adds a different prefix, 65607986.";
body[x_] := DeleteCases[x, {"Output", _}];
counts[x_, target_] := Total[StringCount[Cases[body[x], _String, Infinity], target]];
If[body[a] === body[b],
  check[counts[a,old]+counts[a,fixed] == 1,"All non-output cells match."],
  check[counts[a,old]==1 && counts[b,fixed]==1 &&
        (body[a] /. s_String /; StringContainsQ[s,old] :> StringReplace[s,old->fixed]) === body[b],
        "All non-output cells match except the reviewed tower correction."]];
outputs[cs_] := Cases[cs, {"Output", c_} :> c];
u = outputs[a]; v = outputs[b];
check[Length[u] == 8 && Count[a, {"Input", _}] == 8, "Eight inputs and eight outputs."];
static = {1,2,3,4,6,7};
check[u[[static]] === v[[static]], "All exhibits, directory check, theorem types and axioms match."];
norm[s_] := StringReplace[s, RegularExpression["LeanLinkTmp[0-9]+x[0-9]+"] -> "TemporaryModule"];
terms[expr_] := Sort[Cases[expr, Wolfram`LeanLink`LeanTerm[as_Association] :> {norm[as["Name"]],as["Kind"]}, Infinity]];
ta = terms[u[[5]]]; tb = terms[v[[5]]];
check[Length[ta] > 0 && ta === tb, "Same " <> ToString[Length[ta]] <> " Lean names and kinds after sorting and normalizing the temporary module."];
kernel[expr_] := Cases[expr, Success["KernelChecked", as_Association] :>
  {as["Declarations"], norm[as["Module"]], as["MessageTemplate"], as["MessageParameters"] /. s_String :> norm[s]}, Infinity];
check[kernel[u[[8]]] === kernel[v[[8]]] && MatchQ[kernel[u[[8]]], {{722, "TemporaryModule", _String, {722, "TemporaryModule"}}}],
      "Matching successful kernel checks of 722 declarations after normalizing the temporary module."];
