#!/usr/bin/env bash
# In a scratch directory only. Reuse the private enumeration lemmas of S39.
set -euo pipefail
src="$1/lean/Ruliology/CellularAutomata/Rule30Certificates/TemporalPairsControl.lean"
test "$(shasum -a 256 "$src" | cut -d' ' -f1)" = af47498bb170f0eda4345d260ae24cd911bfb4f3e2121131aa5b46c79875ab22
sed -e '/^\/-- Every prescribed eastern tail/,$d' -e 's/^private //' \
  -e 's/namespace FourColumnBoundary/namespace BallotCodes/' "$src" > Codebook.lean
printf '\nend BallotCodes\nend Ruliology.CellularAutomata.Rule30TemporalPairs\n' >> Codebook.lean
