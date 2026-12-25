#!/bin/sh
# Pass the built kit's lean directory. Run with the Lean 4.35.0 toolchain.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="${1:?Supply the absolute path to the built kit lean directory}/.lake/build/lib/lean:$PWD"
export ELAN_TOOLCHAIN="$(cat "$1/lean-toolchain")"
for file in PairedSpacing WestTransfer Restart; do
    lean -o "$file.olean" "$file.lean"
    leanchecker "$file"
done
lean Check.lean
