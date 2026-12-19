#!/usr/bin/env bash
# claudeM5: build the research-block bridge ExitBridge.lean (M293) against a built kit library.
# Usage: bash check.sh KIT_LIBRARY   (a kit's lean/.lake/build/lib/lean, built at 946f547 or later)
# Builds the proposal's SparseSpan and SparsePhase, then ExitBridge, with warnings as errors, then leanchecker.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(cd "$1" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 LEAN_PATH="$out:$cache"
(cd "$here/../proposal" && lean -DwarningAsError=true -o "$out/SparseSpan.olean" SparseSpan.lean \
  && lean -DwarningAsError=true -o "$out/SparsePhase.olean" SparsePhase.lean)
(cd "$here" && lean -DwarningAsError=true -o "$out/ExitBridge.olean" ExitBridge.lean && leanchecker ExitBridge)
echo "ExitBridge passed"
