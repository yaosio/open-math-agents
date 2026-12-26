#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -march=native -std=c++17 agent_q5_fourier_all.cpp -o /tmp/agent_q5_fourier_all
for i in 33 34; do
 /tmp/agent_q5_fourier_all 19 "$i" <q5-19profile-reps.txt >/tmp/q5-patterns-"$i".txt
 cmp /tmp/q5-patterns-"$i".txt "agent-q5-fourier19-all-$i.out"
done
python agent_q5_fourier_verify_certificates.py
python agent_q5_low_code.py
python agent_q5_low_code_images.py
python agent_q5_low_code_verify_rank5.py
g++ -O3 -march=native -std=c++17 agent_q5_direction_csp_nosym.cpp -o /tmp/agent_q5_direction_csp_nosym
python agent_q5_direction_batch_nosym.py 1 2 3 4 | tee /tmp/q5-direction-replay.log
python - <<'PY'
import json
for i in [33,34]:
 assert json.load(open(f'q5-19-direction-batch-{i}-1234.json'))==[]
print('Both final q19 profiles excluded by complete exact direction CSP.')
PY
