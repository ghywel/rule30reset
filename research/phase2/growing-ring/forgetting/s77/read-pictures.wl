(* claudeM5 (S77). Run with wolframscript -file read-pictures.wl PATH/essay.nb.
   Measures what the pictures of the finished notebook show, from the boxes stored in them. *)
nb = Get[Last[$ScriptCommandLine]]; ok = {};
say[name_, test_, what_] := (AppendTo[ok, test]; Print[If[test, "ok   ", "FAIL "], name, ": ", what]);
near[a_, b_] := Max[Abs[List @@ a - b]] < 0.002;
pics = Cases[nb, GraphicsBox[a_, ___] :> a, Infinity]; rgb = List @@@ (RGBColor /@ {"#f47230", "#b9d6f7"});
(* 1: the state graph of the ring of 11 cells; each dot is a disk with a colour of its own *)
dots = First[SortBy[Cases[#, {___, c_RGBColor, ___, TagBox[DiskBox[_, _], ___], ___} | {___, c_RGBColor, ___, DiskBox[_, _], ___} :> c, Infinity] & /@ pics, -Length[#] &]];
count = Count[dots, c_ /; near[c, #]] & /@ rgb;
say["state graph", Length[dots] == 188 && count == {32, 16}, {Length[dots], "dots, orange and palest", count}];
(* 2: the shares of the first 16 ticks *)
lines = Cases[pics, LineBox[l_ /; MatrixQ[l, NumericQ] && Length[l] == 16 && l[[All, 1]] == Range[16]] :> l[[All, 2]], Infinity];
say["shares", Length[lines] == 5 && Max[lines] == 1 && Round[lines[[4, {2, 16}]], 0.001] == {0.997, 0.689} && Rest[lines[[5]]] == ConstantArray[0, 15] && lines[[2, 2]] > 0.9 > lines[[1, 2]],
   {Length[lines], "lines, second tick", Round[lines[[All, 2]], 0.001], "sixteenth", Round[lines[[All, 16]], 0.001]}];
(* 3: the word among random cells *)
film = First[Cases[pics, RasterBox[a_, ___] /; Length[Dimensions[a]] == 3 && Dimensions[a][[1]] == 15 :> Reverse[a], Infinity]];
kind = Map[Which[near[#, rgb[[1]]], 3, near[#, List @@ RGBColor["#fde3d2"]], 2, near[#, {1, 1, 1}], 0, True, 1] &, film, {2}];
marked = Map[Select[#, # >= 2 &] - 2 &, kind]; at = First[FirstPosition[#, 2 | 3]] & /@ kind;
say["the word", marked[[1]] == Join[ConstantArray[0, 26], {1, 1, 1, 0, 0, 0, 0, 0}] && Union[Rest[marked]] == {{0, 0, 1, 0, 0, 0}, {0, 1, 1, 1, 1, 0}} && Union[Differences[Rest[at]]] == {-1},
   {Dimensions[kind], "cells, later rows", Union[Rest[marked]], "first orange column", at}];
(* 4: the loops, measured points and the formula, in the natural logarithm *)
p[0] = 3; p[1] = p[2] = 1; p[n_] := p[n] = p[n - 1] + 2 p[n - 3]; model[x_] := With[{n = Round[x]}, Log[N[Sqrt[Pi/2] 2^n/Sqrt[n (1 + p[n])]]]];
curve = First[Cases[pics, LineBox[l_ /; MatrixQ[l, NumericQ] && Length[l] == 43] :> l, Infinity]];
points = Select[Cases[pics, GeometricTransformationBox[_, l_ /; MatrixQ[l] || Depth[l] > 2] :> Cases[l, {_?NumericQ, _?NumericQ}, Infinity], Infinity], Length[#] == 42 &];
points = If[points === {}, First[Cases[pics, PointBox[l_ /; MatrixQ[l, NumericQ] && Length[l] == 42] :> l, Infinity]], First[points]];
off = (#2 - model[#1])/Log[2.] & @@@ points;
say["loops", Max[Abs[curve[[All, 2]] - model /@ curve[[All, 1]]]] < 10^-6 && points[[All, 1]] == Range[5, 46] && Max[Abs[off]] < 1.3,
   {Length[points], "points, log2 of measured over the formula between", Round[MinMax[off], 0.01]}];
If[! And @@ ok, Exit[1]];
