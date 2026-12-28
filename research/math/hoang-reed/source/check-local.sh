#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
FC="$ROOT/toolchain/formal-conjectures"
UP="$ROOT/hoang-reed/upstream"
BIN="$ROOT/toolchain/lean433/lean-4.33.1-linux/bin"
export PATH="$BIN:$PATH"
cd "$FC"
export LEAN_PATH="$UP:${LEAN_PATH:-}"
for f in \
 OMAStatements/S_opg_hoand_reed_conjecture \
 OMAReductions/R_opg_hoand_reed_conjecture_R3 \
 OMAReductions/R_opg_hoand_reed_conjecture_R3_H2_R1 \
 OMAReductions/R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1
do
  lake env lean -R "$UP" -o "$UP/$f.olean" "$UP/$f.lean"
done
lake env lean "$ROOT/hoang-reed/source/H1.lean"
