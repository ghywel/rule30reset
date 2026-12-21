#!/usr/bin/env bash
# Usage: bash verify.sh KIT_CLONE NEW_DIRECTORY [CLONE_WITH_8ceea82]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
wall=
if [[ $# -ge 3 ]]; then wall=$(cd "$3" && pwd); fi
mkdir "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
git clone -q --local --no-checkout "$kit" kit
git -C kit checkout -q --detach 5193a04f6c356a346399439c300263ffdd617cb6
dir=lean/Ruliology/CellularAutomata
unzip -p "$here/../s50/release/S50-review-files.zip" S50-review-files/kit/Rule30ForcingWords.lean > "kit/$dir/Rule30ForcingWords.lean"
echo "2212b38df2db9b5f5ea9b380c124761f0f1ece345660197499c48ddaa0d11ffd  kit/$dir/Rule30ForcingWords.lean" | shasum -a 256 -c -
targets=(Ruliology.CellularAutomata.Rule30{ForcingWords,WhitePulse,PulseRelay,CheckerboardLock,GateClocks,BinaryLimits})
if [[ -n $wall ]]; then
  old=8ceea82cae888b716ba54f0f3137bce697c9d481
  for file in Rule30WallPotential Rule30Certificates/WallPotential; do
    git -C "$wall" show "$old:$dir/$file.lean" > "kit/$dir/$file.lean"
  done
  targets+=(Ruliology.CellularAutomata.Rule30WallPotential)
fi
(cd kit/lean && lake build "${targets[@]}") > lake.log 2>&1 || { tail -50 lake.log; exit 1; }
export LEAN_PATH="$PWD:$PWD/kit/lean/.lake/build/lib/lean"
ns=Ruliology.CellularAutomata.Rule30SharpPrefix
check() {
  local name=$1
  shift
  cp "$here/$name.lean" .
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
  leanchecker "$name" > "$name.replay"
  local flags=()
  for h in "$@"; do flags+=(--headline "$ns.$h"); done
  lean --run kit/Check.lean "$name" --claim partial "${flags[@]}" > "$name.log"
  python3 -I - "$name" "$@" <<'PY'
import json, sys
s = open(sys.argv[1]+'.log').read()
r = json.loads(s[s.index('{"claim"'):])
if not (r['replay']['ok'] and r['verdict'] == 'pass' and not r['newAxioms']
    and [h['name'].split('Rule30SharpPrefix.')[1] for h in r['headlines'] if h['ok']] == sys.argv[2:]):
    sys.exit('check failed in '+sys.argv[1])
print(sys.argv[1], len(r['headlines']), 'headlines,', r['replay']['constants'], 'constants, axioms',
      sorted(set(a for h in r['headlines'] for a in h['axioms'])))
PY
}
check Back back
check Detect ahead necessary
check East agree_edge
check Deadline wall_later nine need sufficient reads_of_deadlines determines_of_reads determines_iff reads_iff
check EdgeCode code_edge
check Shortest wallCheck_iff H_le_iff cost_iff shortest_iff sharp_east sharp paired_radii uniform
check Speed builds_iff builds_H H_add H_lower last_deadline refined linear blocks cost_blocks
check Join persist append_H H_witness
check Mean slow_block maximal_mean
check Lower period_barrier unbounded clear_residue eventually_unclear excess_unbounded
if [[ -n $wall ]]; then check Transfer transferred ten; fi
ctl=$(lean --run kit/Check.lean Shortest --claim partial --headline "$ns.sharp" --headline "$ns.no_such" 2>&1 || true)
grep -q '"verdict":"fail"' <<<"$ctl"
echo 'Missing-headline control failed as expected'
