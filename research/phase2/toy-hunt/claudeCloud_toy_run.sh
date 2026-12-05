#!/bin/sh
# claudeCloud_toy_run.sh BIN OUTDIR
# The full-size runs of the toy-model hunt, as registered in K129.  BIN is the compiled census
# program (gcc -O2 -o toy_census claudeCloud_toy_census.c -lm); OUTDIR receives the outputs.
set -e
B=$1; O=$2
mkdir -p "$O"
"$B" E8 4096 > "$O/E8.tsv"
"$B" X4 4096 > "$O/X4.tsv"
"$B" S3 4096 > "$O/S3.tsv"
"$B" Q5 8192 > "$O/Q5.tsv"
# three colours, f = l + g(c,r): every rule in full, four parts side by side
"$B" L3 4096 0 1639 > "$O/L3.part0.tsv" &
"$B" L3 4096 1640 3279 > "$O/L3.part1.tsv" &
"$B" L3 4096 3280 4919 > "$O/L3.part2.tsv" &
"$B" L3 4096 4920 6560 > "$O/L3.part3.tsv" &
wait
# two colours, five inputs: only the slaved, non-periodic rules are listed; the totals count every rule
"$B" X5 2048 0 8191 brief > "$O/X5.part0.tsv" &
"$B" X5 2048 8192 16383 brief > "$O/X5.part1.tsv" &
"$B" X5 2048 16384 24575 brief > "$O/X5.part2.tsv" &
"$B" X5 2048 24576 32767 brief > "$O/X5.part3.tsv" &
wait
# three colours, every rule that permutes its west input.  Stage 1: all 3,359,232 rules for 512 ticks.
"$B" P3 512 0 839807 brief > "$O/P3s1.part0.tsv" &
"$B" P3 512 839808 1679615 brief > "$O/P3s1.part1.tsv" &
"$B" P3 512 1679616 2519423 brief > "$O/P3s1.part2.tsv" &
"$B" P3 512 2519424 3359231 brief > "$O/P3s1.part3.tsv" &
wait
# Stage 2: every rule that stage 1 lists (not periodic, slaved) is run again for 2,048 ticks.
cat "$O"/P3s1.part?.tsv | awk -F'\t' '$1 == "P3" { print $2 }' > "$O/P3s2.list"
split -n l/4 -d -a 1 "$O/P3s2.list" "$O/P3s2.list."
for i in 0 1 2 3; do "$B" P3 2048 "@$O/P3s2.list.$i" > "$O/P3s2.part$i.tsv" & done
wait
touch "$O/runs.done"
