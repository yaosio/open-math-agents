#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
cd "$ROOT"
mkdir -p out
export LEAN_PATH="$ROOT/out:$ROOT/src:$(lake env printenv LEAN_PATH)"
while IFS= read -r mod; do
  [ -n "$mod" ] || continue
  lean --root="$ROOT/src" -j1 -o "$ROOT/out/$mod.olean" "$ROOT/src/$mod.lean"
done < build-order.txt
