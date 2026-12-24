#!/usr/bin/env bash
# Build and gate-check the S58 portal notebook preview against a clean build of the verifier pin (5fb5915).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
pin=$(cd "$1" && pwd)
test "$(git -C "$pin" rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
git -C "$pin" diff --quiet HEAD -- lean Check.lean
mkdir "$2"
out=$(cd "$2" && pwd)
cp "$here"/{authors.txt,abstract.txt,headlines.txt,Rule30Submission.lean} "$out/"
python3 -I "$root/research/phase2/revisions/claudeM5_fill_essay.py" "$here/essay-draft.md" "$out"
wolframscript -file "$root/tools/portal/build_notebook.wl" "$out" "$pin"
cd "$out"
python3 -I - <<'PY'
from pathlib import Path
import json
a=json.loads(Path('build.json').read_text())
assert all(a[k] for k in ('built','iconized','embedded_source_matches','abstract_matches','kernelcheck_ok')), a
assert not any(a[k] for k in ('local_paths','message_cells','failed_outputs','hidden_sources')), a
assert a['output_cells']==8, a['output_cells']
PY
cp essay.nb S58-preview.nb
zip -Xq preview.zip S58-preview.nb
