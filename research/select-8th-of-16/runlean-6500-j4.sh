#!/bin/bash
set -e
R=/workspace/scratch/dafcb3ee3e4b
S="$R/wiki-lean-setup"
export PATH="$S/lean-4.33.1-linux/bin:$PATH"
cd "$S/formal-conjectures"
export LEAN_PATH="$R/cs-select-8th-dec23/lb-compat:$R/cs-select-8th-dec23:$(lake env printenv LEAN_PATH)"
lean --root="$R/cs-select-8th-dec23" -j4 -M 6500 "$@"
