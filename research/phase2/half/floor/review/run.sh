#!/bin/sh
# Exact lists behind the review of E3. Usage: sh run.sh
set -e
here=$(cd "$(dirname "$0")" && pwd); w=$(mktemp -d); trap 'rm -r "$w"' EXIT
c++ -O2 -std=c++17 -o "$w/periods" "$here/periods.cpp"; c++ -O2 -std=c++17 -o "$w/rings" "$here/rings.cpp"
echo "Every evolution of temporal period P"
for p in 1 2 3 4 5 6 7 8 9 10 11 12 13; do "$w/periods" $p; done
echo "Every cycle on rings of 2 to 25 cells, lowest density for each longest white run"
for n in $(seq 2 25); do "$w/rings" $n; done | awk '{if(!($2 in b)||$3<b[$2]){b[$2]=$3;t[$2]=$0}} END{for(k in t)print t[k]}' |
  sort -k2n | awk '{printf "run %2d  density %.5f  %s/%s  ring %d\n",$2,$3,$4,$5,$1}'
