#!/usr/bin/env bash
# usage: verify.sh <built kit lib dir> <Check.lean> [stand-in root source]
# Builds Rule30Submission.lean in a scratch folder, runs the kit checker on the six headlines, a missing-name
# control, and leanchecker. With a third argument that file is compiled as Rule30PrizeKit (no Mathlib needed).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); lib=$(realpath "$1"); check=$(realpath "$2"); root=${3:+$(realpath "$3")}
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT; cd "$w"
cp "$here/Rule30Submission.lean" "$check" .; export LEAN_PATH=$lib:.
if [ -n "$root" ]; then cp "$root" Rule30PrizeKit.lean; lean -o Rule30PrizeKit.olean Rule30PrizeKit.lean; fi
lean -DwarningAsError=true -o Rule30Submission.olean Rule30Submission.lean
heads=(); while read -r h; do heads+=(--headline "$h"); done < "$here/headlines.txt"
lean --run Check.lean Rule30Submission --claim partial "${heads[@]}" > out.txt 2>/dev/null || true
lean --run Check.lean Rule30Submission --claim partial --headline Rule30Submission.missing > bad.txt 2>/dev/null || true
python3 -I - "$w" <<'P'
import json, sys
def read(n):
    t = open(f'{sys.argv[1]}/{n}').read(); return json.loads(t[t.index('{"claim"'):])
a, b = read('out.txt'), read('bad.txt')
print('verdict', a['verdict'], '|', sum(h['ok'] for h in a['headlines']), 'of', len(a['headlines']), 'headlines |',
      a['replay']['constants'], 'constants | new axioms', a['newAxioms'])
for h in a['headlines']: print('  ', h['name'], h['axioms'])
print('missing-name control:', b['verdict'])
assert a['verdict'] == 'pass' and b['verdict'] == 'fail'
P
leanchecker Rule30Submission && echo "leanchecker accepts"
