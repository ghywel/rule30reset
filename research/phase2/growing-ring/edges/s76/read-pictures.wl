(* claudeM5 (S76). Run with wolframscript -file read-pictures.wl PATH/essay.nb.
   Measures what the pictures of the finished notebook show, from the cells stored in them. *)
nb = Get[Last[$ScriptCommandLine]];
take[dims_] := Map[Round[255 #] &, Reverse /@ Cases[nb, RasterBox[a_, ___] /; Dimensions[a] == dims :> a, Infinity], {4}];
{edge, film, halves} = take /@ {{91, 181, 3}, {30, 330, 3}, {81, 231, 3}};
If[Length /@ {edge, film, halves} =!= {1, 1, 2}, Print["pictures missing ", Length /@ {edge, film, halves}]; Exit[2]];
edge = First[edge]; film = First[film];
dark = {13, 87, 176}; light = {185, 214, 247}; grey = {204, 204, 204}; white = {255, 255, 255};
black[c_] := c === grey && "same" || c === dark;
changed = Map[Boole[# === dark || # === light] &, edge, {2}];
value = Map[Switch[#, white, 0, grey, 1, dark, 1, light, 0] &, edge, {2}];
first = Min[Cases[Position[changed, 1], {_, x_} :> x - 91]];
east = Table[Last[Flatten[Position[row, 1]]] - 91, {row, changed}];
Print["first changed column: ", first, "; column 0 from the top: ", StringJoin[ToString /@ value[[;; 24, 91]]]];
Print["last changed column at ticks 0, 10, ..., 60: ", east[[1 ;; 61 ;; 10]]];
orangeAt = Flatten[Position[Transpose[film], c_ /; MemberQ[c, {244, 114, 48}], {1}, Heads -> False]];
Print["orange columns of the film: ", orangeAt - 330];
ring = film[[All, ;; 175]] === film[[All, 156 ;;]];
Print["the film repeats after 155 columns: ", ring];
left = halves[[All, All, ;; 160]]; right = halves[[All, All, 162 ;;]];
Print["the two left sides are the same: ", left[[1]] === left[[2]], ", the two right sides differ: ", right[[1]] =!= right[[2]]];
back = left[[1, All, ;; 19]] === left[[1, All, 139 ;; 157]];
Print["they repeat every 138 columns up to column -4: ", back];
ok = {first === -7, StringJoin[ToString /@ value[[All, 91]]] === StringTake[StringRepeat["01111111", 12], 91],
   And @@ Table[east[[t + 1]] === First[east] + t, {t, 0, 90 - First[east]}], orangeAt - 330 === {-310, -155, 0}, ring, left[[1]] === left[[2]], right[[1]] =!= right[[2]], back};
Print["as the text says: ", ok]; If[! And @@ ok, Exit[1]];
