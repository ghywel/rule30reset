(* Supply tools/portal/nbchecks.wl and the extracted packet/ directory. *)
{checks, packet} = Take[$ScriptCommandLine, -2];
Get[checks];
nb = Import[FileNameJoin[{packet,"essay.nb"}],"NB"];
md = utf8File[FileNameJoin[{packet,"essay.md"}]];
links = StringCases[First[StringCases[md, StartOfLine~~"Sources:"~~Shortest[x___]~~EndOfLine:>x]],
                       "]("~~u:(Except[")"]..)~~")" :> u];
all = DeleteDuplicates[Cases[nb, URL[u_String] :> u, Infinity]];
If[Length[links] != 7 || Length[all] != 15 || hiddenSources[md, nb] =!= {}, Exit[1]];
part = Drop[nb[[1]], First[FirstPosition[nb[[1]],Cell["References", ___],{}, {1}]]];
visible = Cases[part, ButtonBox[_,___,ButtonData->{URL[u_String],_},___] :> u, Infinity];
If[Complement[links,visible] =!= {}, Exit[2]];
Do[If[hiddenSources[md,nb /. URL[u_String] /; u == v :> URL["https://example.invalid/"]] =!= {v},Exit[3]],{v,links}];
Print["All 7 listed sources are visible links under References. Each individual missing-link control was rejected."];
Print["15 distinct URLs in the notebook."];
Scan[Print, Sort[all]];
