Here is a small example. Rule 30 takes the left parent XOR the OR
of the middle and right parents. A black cell is 1 and a white cell
is 0. The seed is at the top. The orange line runs along the centre
column. The two blue boxes start at the moving western edge.

```wl
Module[{x = CellularAutomaton[30, {{1}, 0}, 34], blue = RGBColor[0, .38, .78]},
 Graphics[{
   Raster[Reverse[1 - x], {{-34.5, -34.5}, {34.5, .5}}, {0, 1}],
   {RGBColor[.88, .32, .05], AbsoluteThickness[1.8],
    Line[{{.56, .7}, {.56, -34.5}}],
    Text[Style["Centre", 13, Bold], {6, 0}],
    {FaceForm[None], EdgeForm[Directive[RGBColor[.88, .32, .05], AbsoluteThickness[1.8]]],
     Rectangle[{-.56, -33.5}, {.56, -30.5}]}},
   {blue, AbsoluteThickness[1.8], FaceForm[None],
    Table[{EdgeForm[Directive[blue, AbsoluteThickness[1.8]]],
      Rectangle[{-t - .5, -t - .5}, {7.5 - t, .5 - t}],
      Text[Style[Row[{"Tick ", t}], 12], {-t - 5, -t}]}, {t, {8, 10}}]}
   }, PlotRange -> {{-35, 35}, {-35, 1.5}}, ImageSize -> 650,
  Background -> White]]
```

Read the two boxes from left to right. Both give **11001000**.
The next cells differ. Thus T = 8, p = 2 and k = 7. The waiting
time is 23 ticks. At tick 31 the centre can stay white for at
most 31 − 7 + 2 = 26 ticks. In fact it stays white for two ticks
and is black at tick 33. The orange box marks these three ticks.
