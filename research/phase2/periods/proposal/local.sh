#!/usr/bin/env bash
# Independent modular checks, with a prebuilt kit's Lean library directory.
# Keep the two SparseSpan variants in distinct output directories.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=$(cd "$1" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 LEAN_PATH="$out:$cache"
build() {
  (cd "$1"; echo "$2"; lean -j1 -DwarningAsError=true -o "$out/$2.olean" "$2.lean"; leanchecker "$2")
}
build "$here" SparseSpan
build "$here/.." ThreeWhites
build "$here" SparsePhase
build "$here/../../tensor" Delayed
build "$here/../../tensor" Aligned
build "$here/.." Small
build "$here" DiagonalBridge
