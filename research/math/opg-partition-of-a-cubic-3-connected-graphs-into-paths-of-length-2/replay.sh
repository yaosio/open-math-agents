#!/bin/bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
ln -s "$here" "$tmp/p3"; cd "$tmp"
if [[ -f p3/prior-work/minleaf.pdf ]];then
 python p3/source/extract30.py
fi
python p3/source/check30.py
g++ -O3 -std=c++17 p3/source/tracecheck.cpp -o /tmp/p3trace-replay
/tmp/p3trace-replay <p3/results/nontraceable30.g6
python p3/source/zero_cover.py
python p3/source/flow_construct.py
python p3/source/zero_demo.py
