#!/usr/bin/env bash
# Scratch feasibility check, not a packet. Argument: built verifier Lake project.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
kit="$(cd "${1:?pass the verifier Lake directory}" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
lp="$(cd "$kit" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp:$lp"
echo "kit $(git -C "$kit" rev-parse HEAD)"
cd "$tmp"
python3 -B "$here/graph.py" > Nine.lean
{
  echo 'import Ruliology.CellularAutomata.Rule30Prize'
  echo 'import Ruliology.CellularAutomata.Rule30Diagonals'
  echo 'namespace Rule30Submission'
  for f in "$here"/../damage-pyramid/DamagePyramid.lean "$here"/{Growth,Retreat,Ride,Discount,Five,Eight}.lean Nine.lean "$here"/Six.lean; do
    sed '/^import /d' "$f"
    echo
  done
  echo 'end Rule30Submission'
} > Rule30Submission.lean
shasum -a 256 Rule30Submission.lean
lean -DwarningAsError=true -o Rule30Submission.olean Rule30Submission.lean
leanchecker Rule30Submission
args=()
for h in DamagePyramid.{sign_top,advance,hold,retreat_one,retreat_sign,collapse,two_row_bound,Discount.discount96,Discount.convergence_iff,Discount.sum_recovers,Five.exact_damage,Eight.exact_damage} Ride.growth Nine.prefix_nine Nine.no_nine Six.six Six.no_six; do
  args+=(--headline "Rule30Submission.$h")
done
(cd "$kit" && lean --run ../Check.lean Rule30Submission --claim partial "${args[@]}") > check.out 2>&1 || true
python3 - <<'PY'
import json
s = open('check.out').read()
if '{"claim"' not in s:
    raise SystemExit(s[-1200:])
d = json.loads(s[s.index('{"claim"'):].splitlines()[0])
for k in ('verdict', 'replay', 'importsStatements', 'newAxioms'):
    print(k, d[k])
print('headlines', sum(bool(h.get('ok')) for h in d['headlines']), '/', len(d['headlines']))
assert d['importsStatements'] and not d['newAxioms'] and all(h.get('ok') for h in d['headlines'])
assert d['verdict'].lower() in ('pass', 'ok', 'verified'), s[-1200:]
PY
