#!/usr/bin/env bash
# bash reproduce.sh NEW_OUTPUT_DIRECTORY [BUILT_KIT]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
if [[ $# -ge 2 ]]; then kit=$(cd "$2" && pwd); fi
cd "$out"
for src in census wheels; do
   c++ -std=c++17 -Wall -Wextra -Werror -O3 "$here/$src.cpp" -o "$src"
done
./census 1048576 > counts.bin
./wheels 20 > regions.txt 2> cuts.txt
diff -u "$here/cuts.txt" cuts.txt
shasum -a 256 -c - <<'DIGESTS'
03450dd4ea230197afe1c80dc1f01264cf173a815c820dd3761e7b7fcd4f0e46  counts.bin
d10c4ca43fbd50984db195fef1035121d1224e3cac4c53d6c50834da03366a7a  regions.txt
DIGESTS
python3 -I "$here/totals.py" counts.bin regions.txt rule30-population.csv.gz > totals.txt
python3 -I "$here/check.py" counts.bin regions.txt > check.txt
python3 -I "$here/cohorts.py" counts.bin > cohorts.txt
python3 -I "$here/laws.py" counts.bin > laws.txt
for f in totals check cohorts laws; do diff -u "$here/$f.txt" "$f.txt";echo "$f reproduced";done
if [[ $# -ge 2 ]]; then
    bash "$here/verify.sh" "$kit" "$out/lean" > verified.txt
    diff -u "$here/verified.txt" verified.txt
    cat verified.txt
fi
