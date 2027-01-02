#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
clang++ -O3 -Wall -Wextra -std=c++20 breathing_ring.cpp -o "$TMP/breathing_ring"
clang++ -O3 -Wall -Wextra -std=c++20 breathing_check.cpp -o "$TMP/breathing_check"
{
  echo "=== breathing_ring ==="
  "$TMP/breathing_ring"
  echo
  echo "=== breathing_check ==="
  "$TMP/breathing_check"
} | tee verified.txt
