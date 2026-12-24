#!/bin/bash
set -e
R=/workspace/scratch/dafcb3ee3e4b
S="$R/wiki-lean-setup"
export PATH="$S/lean-4.33.1-linux/bin:$PATH"
cd "$S/formal-conjectures"
export LEAN_PATH="/tmp/mod16-compiled:$R/cs-select-8th-dec23/lb-compat:$R/cs-select-8th-dec23:$(lake env printenv LEAN_PATH)"
lean --root="$R/cs-select-8th-dec23" -j1 -M 6000 "$@"
