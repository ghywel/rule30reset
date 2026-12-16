#!/usr/bin/env bash
# Argument: a kit Lake directory with Rule30UniformEntry built, e.g. the lean/ directory of PR 680.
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
cp "$here"/../second-reading/SecondReading.lean "$here"/{Bias,Decode,Events,Threshold}.lean "$tmp/"
(cd "$root" && python3 -B "$here/cert.py") > "$tmp/OnePhase.lean"
cd "$tmp"
for m in SecondReading OnePhase Decode Bias Threshold Events; do
  shasum -a 256 "$m.lean"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker "$m"
done
cat > Audit.lean <<'END'
import Bias
import Threshold
import Events
#print axioms OnePhase.finite_windows
#print axioms OnePhase.lengths
#print axioms OnePhase.walk
#print axioms OnePhase.white_digit
#print axioms OnePhase.black_digit
#print axioms OnePhase.sparse_both
#print axioms OnePhase.leading_tests
#print axioms OnePhase.bias
#print axioms OnePhase.inside
#print axioms OnePhase.offset_aperiodic
#print axioms Events.start
#print axioms Events.no_bit
END
lean Audit.lean | tee result
if grep -E 'sorryAx|ofReduceBool|trustCompiler' result; then exit 1; fi
