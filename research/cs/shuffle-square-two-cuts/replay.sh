#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p work
url='https://raw.githubusercontent.com/PythonProgrammer77/open-math-agents/72b5e97538db6308d45c6c3b4acf5ea44fbd2c89/research/cs/shuffle-square-two-cuts/fourteen-runs/certificate.json.xz.b64'
test -f work/certificate.json.xz.b64 || curl -fL "$url" -o work/certificate.json.xz.b64
printf '%s  %s\n' '534eedca38451b6366d5c762ee1fe957107f7b1a42f41de276182bcdf7e015d8' work/certificate.json.xz.b64 | sha256sum -c -
printf '%s  %s\n' 'b1cbcb863f6e2f1c22a3a91865aae5935d4a8a84339c2e83a0a451481cc43489' certificates/dual14-pruned.txt.xz | sha256sum -c -
xz -dc certificates/dual14-pruned.txt.xz > work/dual.txt
python3 source/pack_certificate.py work/certificate.json.xz.b64 work/fourteen.bin
g++ -O3 -std=c++17 source/native_check.cpp -o work/native_check
g++ -O3 -std=c++17 source/dual_check_fast.cpp -o work/dual_check_fast
time work/native_check work/fourteen.bin
time work/dual_check_fast --verify work/fourteen.bin work/dual.txt
