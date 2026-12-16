#!/usr/bin/env bash
# KIT is a Lake project with the imports in README.md built.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
kit="$(cd "${1:-$here/../../../../Rule30PrizeKit/lean}" && pwd)"
root="$(cd "$here/../../../.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
lp="$(cd "$kit" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp:$lp"
printf 'Lake project %s, generator kit %s\n' "$(git -C "$kit" rev-parse --short HEAD)" "$(git -C "$root/Rule30PrizeKit" rev-parse --short HEAD)"
cp "$here"/../second-reading/SecondReading.lean "$here"/../one-phase/{Bias,Decode}.lean "$here"/*.lean "$tmp/"
(cd "$root" && python3 -B "$here/../one-phase/cert.py") > "$tmp/OnePhase.lean"
cd "$tmp"
for m in SecondReading OnePhase Decode Bias East Margin Doubles West; do
  shasum -a 256 "$m.lean"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker "$m"
done
cat > Audit.lean <<'END'
import Doubles
import West
#print axioms East.ordinary
#print axioms East.bounds
#print axioms East.interior
#print axioms OrdinaryMargin.drop
#print axioms OrdinaryMargin.margin
#print axioms OrdinaryMargin.returns
#print axioms OrdinaryMargin.eastern
#print axioms OrdinaryMargin.bounded_residual
#print axioms OrdinaryMargin.one_column
#print axioms West.seed_digit
#print axioms West.extend
END
lean Audit.lean | tee result
if grep -E 'sorryAx|ofReduceBool|trustCompiler' result; then exit 1; fi
cc -DVERIFY_WHOLE -std=c11 -O3 -Wall -Wextra -Werror "$here/seed.c" -o seed
./seed > seed.txt
diff -u "$here/seed.txt" seed.txt
python3 -B "$here/direct.py"
shasum -a 256 seed.txt
