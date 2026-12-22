#!/usr/bin/env bash
# bash verify.sh BUILT_KIT_CHECKOUT OUTPUT_DIRECTORY
# Builds gptM5's Census, Spacing and Displacements, then Reflection on top, with warnings as errors,
# replays Reflection with leanchecker, runs the kit's partial checker on its headlines, and a control.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
mkdir -p "$2"
cd "$2"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$PWD:$kit/lean/.lake/build/lib/lean"
cp "$here/../Census.lean" "$here/../spacing/Spacing.lean" "$here/../spacing/Displacements.lean" "$here/Reflection.lean" .
for m in Census Spacing Displacements Reflection; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
ns=Ruliology.CellularAutomata.Rule30Reflection
heads=(flip reflect origin from_white from_black twice seed_white seed_black seed)
leanchecker Reflection > Reflection.replay
args=(); for h in "${heads[@]}"; do args+=(--headline "$ns.$h"); done
lean --run "$kit/Check.lean" Reflection --claim partial "${args[@]}" > Reflection.log
python3 -I - "$ns" "${heads[@]}" <<'PY'
import json, sys
from pathlib import Path
ns, heads = sys.argv[1], sys.argv[2:]
text = Path("Reflection.log").read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x["replay"]["ok"] and x["verdict"] == "pass" and not x["newAxioms"]
assert all(z["standardAxioms"] for z in x["declared"])
assert [z["name"] for z in x["headlines"] if z["ok"]] == [ns + "." + h for h in heads]
print("Reflection.lean", len(x["headlines"]), "headlines", x["replay"]["constants"], "constants, no new axioms")
PY
lean --run "$kit/Check.lean" Reflection --claim partial --headline "$ns.noSuchHeadline" > control.log 2>&1 || true
python3 -I - <<'PY'
import json
from pathlib import Path
text = Path("control.log").read_text()
x = json.loads(text[text.index('{"claim"'):])
assert x["replay"]["ok"] and x["verdict"] == "fail"
print("Missing headline fails as expected")
PY
